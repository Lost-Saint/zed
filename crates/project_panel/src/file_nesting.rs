use collections::{HashMap, HashSet};
use regex::Regex;
use util::ResultExt as _;

pub struct FileNestingPatterns {
    patterns: Vec<FileNestingPattern>,
}

struct FileNestingPattern {
    parent_regex: Regex,
    child_patterns: Vec<ChildPattern>,
}

enum ChildPattern {
    Exact(String),
    Wildcard(Wildcard),
}

/// A pattern split on `*`. Matching compares literal segments instead of
/// compiling a regex, because child templates are expanded separately for
/// every parent file, and values substituted into them must stay literal.
struct Wildcard {
    first: String,
    middle: Vec<String>,
    last: String,
}

impl ChildPattern {
    fn parse(template: &str) -> Self {
        let mut segments = template.split('*').map(str::to_string);
        let first = segments.next().unwrap_or_default();
        let mut middle: Vec<String> = segments.collect();
        match middle.pop() {
            Some(last) => Self::Wildcard(Wildcard {
                first,
                middle,
                last,
            }),
            None => Self::Exact(first),
        }
    }

    fn matches(&self, values: &TemplateValues, child_name: &str) -> bool {
        match self {
            Self::Exact(template) => values.expand(template) == child_name,
            Self::Wildcard(wildcard) => wildcard.expand(values).matches(child_name),
        }
    }
}

impl Wildcard {
    fn expand(&self, values: &TemplateValues) -> Self {
        Self {
            first: values.expand(&self.first),
            middle: self
                .middle
                .iter()
                .map(|segment| values.expand(segment))
                .collect(),
            last: values.expand(&self.last),
        }
    }

    fn matches(&self, name: &str) -> bool {
        let Some(rest) = name.strip_prefix(self.first.as_str()) else {
            return false;
        };
        let Some(mut rest) = rest.strip_suffix(self.last.as_str()) else {
            return false;
        };
        // With only `*` wildcards, taking the leftmost occurrence of each
        // middle segment never rules out a match that a later one would allow.
        for segment in &self.middle {
            let Some((_, after)) = rest.split_once(segment.as_str()) else {
                return false;
            };
            rest = after;
        }
        true
    }
}

impl FileNestingPattern {
    fn claims(&self, parent_name: &str, child_name: &str, dirname: &str) -> bool {
        let Some(captures) = self.parent_regex.captures(parent_name) else {
            return false;
        };
        let values = TemplateValues::new(&captures, parent_name, dirname);
        self.child_patterns
            .iter()
            .any(|child_pattern| child_pattern.matches(&values, child_name))
    }
}

impl FileNestingPatterns {
    pub fn new(patterns: &HashMap<String, String>) -> Self {
        let patterns = patterns
            .iter()
            .filter_map(|(parent_pattern, child_patterns)| {
                let child_patterns: Vec<ChildPattern> = child_patterns
                    .split(',')
                    .map(str::trim)
                    .filter(|child| !child.is_empty())
                    .map(ChildPattern::parse)
                    .collect();
                if child_patterns.is_empty() {
                    return None;
                }
                Some(FileNestingPattern {
                    parent_regex: compile_parent_pattern(parent_pattern)?,
                    child_patterns,
                })
            })
            .collect();
        Self { patterns }
    }

    pub fn is_empty(&self) -> bool {
        self.patterns.is_empty()
    }

    /// Given the file names of one directory's children, returns for each name
    /// the index of the name it nests under, if any.
    ///
    /// Like VS Code, the nesting relation is transitive and flattened to at
    /// most two levels: when `foo.js` nests under `foo.ts` and `foo.min.js`
    /// nests under `foo.js`, both files end up grouped directly under `foo.ts`.
    /// A file that is both nested and a parent of others is still displayed as
    /// a flat child of its root ancestor. Cycles (including mutual nesting)
    /// resolve to no nesting rather than hanging or panicking.
    pub fn nesting_parents(&self, names: &[&str], dirname: &str) -> Vec<Option<usize>> {
        if self.patterns.is_empty() {
            return vec![None; names.len()];
        }

        let name_to_index: HashMap<&str, usize> = names
            .iter()
            .enumerate()
            .map(|(index, name)| (*name, index))
            .collect();

        // Direct nesting edges, child -> parents. A file may appear here both
        // as a child and as a parent; flattening to roots happens below.
        let mut direct_parents: Vec<Vec<usize>> = vec![Vec::new(); names.len()];
        for (parent_index, parent_name) in names.iter().enumerate() {
            for pattern in &self.patterns {
                let Some(captures) = pattern.parent_regex.captures(parent_name) else {
                    continue;
                };
                let values = TemplateValues::new(&captures, parent_name, dirname);
                for child_pattern in &pattern.child_patterns {
                    match child_pattern {
                        ChildPattern::Exact(template) => {
                            if let Some(child_parents) = name_to_index
                                .get(values.expand(template).as_str())
                                .and_then(|child_index| direct_parents.get_mut(*child_index))
                            {
                                child_parents.push(parent_index);
                            }
                        }
                        ChildPattern::Wildcard(wildcard) => {
                            // Expanded once per parent, not once per candidate.
                            let matcher = wildcard.expand(&values);
                            for (child_parents, child_name) in direct_parents.iter_mut().zip(names)
                            {
                                if matcher.matches(child_name) {
                                    child_parents.push(parent_index);
                                }
                            }
                        }
                    }
                }
            }
        }
        for (child_index, parents) in direct_parents.iter_mut().enumerate() {
            parents.retain(|parent| *parent != child_index);
            parents.sort_unstable();
            parents.dedup();
        }

        let mut visited = HashSet::default();
        let mut roots = Vec::new();
        direct_parents
            .iter()
            .enumerate()
            .map(|(child_index, parents)| {
                if parents.is_empty() {
                    return None;
                }
                visited.clear();
                roots.clear();
                Self::matrix_root_ancestors(child_index, &direct_parents, &mut visited, &mut roots);
                preferred_root(&roots, child_index, names)
            })
            .collect()
    }

    /// All root ancestors of `file` from a precomputed direct-parent matrix.
    ///
    /// Like VS Code's `findAllRootAncestors`, files stay in `visited` for the
    /// whole search instead of only while on the current path. Every root
    /// reachable through a revisited file was already collected on its first
    /// visit, and tracking only the current path would enumerate every simple
    /// path, which is factorial when files claim each other (for example
    /// `{"*.ts": "*.d.ts"}` makes every `.d.ts` file claim every other one).
    fn matrix_root_ancestors(
        file: usize,
        direct_parents: &[Vec<usize>],
        visited: &mut HashSet<usize>,
        roots: &mut Vec<usize>,
    ) {
        if !visited.insert(file) {
            return;
        }
        let Some(parents) = direct_parents.get(file) else {
            return;
        };
        if parents.is_empty() {
            roots.push(file);
            return;
        }
        for &parent in parents {
            Self::matrix_root_ancestors(parent, direct_parents, visited, roots);
        }
    }

    /// Index of the file `names[file_index]` nests under, if any, resolving
    /// transitively to the root ancestor like [`Self::nesting_parents`].
    ///
    /// Only the ancestors of one file are explored instead of mapping the
    /// whole directory, so revealing a file stays cheap enough for the UI
    /// thread even in large directories.
    pub fn nesting_parent_of(
        &self,
        names: &[&str],
        file_index: usize,
        dirname: &str,
    ) -> Option<usize> {
        if self.patterns.is_empty() || file_index >= names.len() {
            return None;
        }
        let mut roots = Vec::new();
        self.root_ancestors_of(
            names,
            file_index,
            dirname,
            &mut HashSet::default(),
            &mut roots,
        );
        preferred_root(&roots, file_index, names)
    }

    /// Direct parents of one file: every other file whose patterns claim it.
    fn claiming_parents(&self, names: &[&str], child_index: usize, dirname: &str) -> Vec<usize> {
        let Some(child_name) = names.get(child_index) else {
            return Vec::new();
        };
        names
            .iter()
            .enumerate()
            .filter(|(parent_index, parent_name)| {
                *parent_index != child_index
                    && self
                        .patterns
                        .iter()
                        .any(|pattern| pattern.claims(parent_name, child_name, dirname))
            })
            .map(|(parent_index, _)| parent_index)
            .collect()
    }

    /// Root ancestors of `file`, resolving direct parents on demand. See
    /// [`Self::matrix_root_ancestors`] for why `visited` is never popped.
    fn root_ancestors_of(
        &self,
        names: &[&str],
        file: usize,
        dirname: &str,
        visited: &mut HashSet<usize>,
        roots: &mut Vec<usize>,
    ) {
        if !visited.insert(file) {
            return;
        }
        let direct = self.claiming_parents(names, file, dirname);
        if direct.is_empty() {
            roots.push(file);
            return;
        }
        for parent in direct {
            self.root_ancestors_of(names, parent, dirname, visited, roots);
        }
    }
}

/// A file can match several unrelated parents and VS Code shows it under each
/// of them. This panel only supports one parent per file, so pick
/// deterministically by name, which is unique within a directory.
fn preferred_root(roots: &[usize], file_index: usize, names: &[&str]) -> Option<usize> {
    roots
        .iter()
        .copied()
        .filter(|root| *root != file_index)
        .min_by_key(|root| names.get(*root))
}

/// The values substituted into child templates for one matching parent file,
/// computed once per parent rather than once per template.
struct TemplateValues<'a> {
    capture: &'a str,
    basename: &'a str,
    extname: &'a str,
    dirname: &'a str,
}

impl<'a> TemplateValues<'a> {
    fn new(captures: &regex::Captures<'a>, parent_name: &'a str, dirname: &'a str) -> Self {
        let (basename, extname) = parent_name
            .rsplit_once('.')
            .filter(|(basename, _)| !basename.is_empty())
            .unwrap_or((parent_name, ""));
        Self {
            capture: captures.get(1).map_or("", |capture| capture.as_str()),
            basename,
            extname,
            dirname,
        }
    }

    fn expand(&self, template: &str) -> String {
        // Both VS Code spellings are accepted; the leading `$` is consumed by
        // the split below.
        let substitutions = [
            ("{capture}", self.capture),
            ("(capture)", self.capture),
            ("{basename}", self.basename),
            ("(basename)", self.basename),
            ("{extname}", self.extname),
            ("(extname)", self.extname),
            ("{dirname}", self.dirname),
            ("(dirname)", self.dirname),
        ];
        let mut result = String::with_capacity(template.len());
        let mut rest = template;
        while let Some((literal, after_dollar)) = rest.split_once('$') {
            result.push_str(literal);
            let substitution = substitutions
                .iter()
                .find_map(|(token, value)| Some((after_dollar.strip_prefix(token)?, *value)));
            match substitution {
                Some((remaining, value)) => {
                    result.push_str(value);
                    rest = remaining;
                }
                None => {
                    result.push('$');
                    rest = after_dollar;
                }
            }
        }
        result.push_str(rest);
        result
    }
}

fn compile_parent_pattern(pattern: &str) -> Option<Regex> {
    let regex_pattern = pattern
        .split('*')
        .map(regex::escape)
        .collect::<Vec<_>>()
        .join("(.*)");
    Regex::new(&format!("^{regex_pattern}$")).log_err()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn patterns(entries: &[(&str, &str)]) -> FileNestingPatterns {
        FileNestingPatterns::new(
            &entries
                .iter()
                .map(|(parent, children)| (parent.to_string(), children.to_string()))
                .collect(),
        )
    }

    #[track_caller]
    fn assert_nesting(patterns: &FileNestingPatterns, names: &[&str], expected: &[(&str, &str)]) {
        assert_nesting_in_dir(patterns, names, "", expected);
    }

    #[track_caller]
    fn assert_nesting_in_dir(
        patterns: &FileNestingPatterns,
        names: &[&str],
        dirname: &str,
        expected: &[(&str, &str)],
    ) {
        let parents = patterns.nesting_parents(names, dirname);
        let actual: Vec<(&str, &str)> = parents
            .iter()
            .enumerate()
            .filter_map(|(child, parent)| parent.map(|parent| (names[child], names[parent])))
            .collect();
        assert_eq!(actual, expected, "for names {names:?}");
    }

    #[test]
    fn test_exact_child_names() {
        let patterns = patterns(&[("package.json", "package-lock.json, .npmrc")]);
        assert_nesting(
            &patterns,
            &["package.json", "package-lock.json", ".npmrc", "index.js"],
            &[
                ("package-lock.json", "package.json"),
                (".npmrc", "package.json"),
            ],
        );
    }

    #[test]
    fn test_capture_expansion() {
        let patterns = patterns(&[("*.ts", "${capture}.js, ${capture}.d.ts")]);
        assert_nesting(
            &patterns,
            &["foo.ts", "foo.js", "foo.d.ts", "bar.js"],
            &[("foo.js", "foo.ts"), ("foo.d.ts", "foo.ts")],
        );
    }

    #[test]
    fn test_file_attribute_expansion() {
        let patterns = patterns(&[("*.test.ts", "${basename}.js, ${extname}.config")]);
        assert_nesting(
            &patterns,
            &["widget.test.ts", "widget.test.js", "ts.config"],
            &[
                ("widget.test.js", "widget.test.ts"),
                ("ts.config", "widget.test.ts"),
            ],
        );
    }

    #[test]
    fn test_literal_dollar_in_pattern() {
        // `$schema.json` is a literal file name, not a substitution: only
        // `schema.json` nests, and a file named `.json` must not.
        let patterns = patterns(&[("$schema.json", "schema.json")]);
        assert_nesting(
            &patterns,
            &["$schema.json", "schema.json", ".json"],
            &[("schema.json", "$schema.json")],
        );
    }

    #[test]
    fn test_literal_star_in_filename() {
        // `a*.ts` contains a literal star; the substituted capture stays
        // literal and must not collect the unrelated `abc.js`.
        let patterns = patterns(&[("*.ts", "${capture}.js")]);
        assert_nesting(
            &patterns,
            &["a*.ts", "a*.js", "abc.js"],
            &[("a*.js", "a*.ts")],
        );
    }

    #[test]
    fn test_substituted_wildcard_is_literal() {
        let patterns = patterns(&[("index.ts", "${dirname}.config")]);
        assert_nesting_in_dir(
            &patterns,
            &["index.ts", "a*b.config", "axxb.config"],
            "a*b",
            &[("a*b.config", "index.ts")],
        );
    }

    #[test]
    fn test_transitive_nesting_flattens_to_root() {
        // Like VS Code, nesting is transitive and flattened: `foo.min.js`
        // nests under `foo.js`, which nests under `foo.ts`, so both generated
        // files end up grouped directly under `foo.ts`.
        let patterns = patterns(&[("*.ts", "${capture}.js"), ("*.js", "${capture}.min.js")]);
        assert_nesting(
            &patterns,
            &["foo.ts", "foo.js", "foo.min.js"],
            &[("foo.js", "foo.ts"), ("foo.min.js", "foo.ts")],
        );
    }

    #[test]
    fn test_no_chains() {
        // `foo.d.ts` nests under `foo.ts` and `foo.d.js` nests under `foo.d.ts`,
        // so transitively everything flattens under the root `foo.ts` instead
        // of forming a displayed chain.
        let patterns = patterns(&[("*.ts", "${capture}.js, ${capture}.d.ts")]);
        assert_nesting(
            &patterns,
            &["foo.ts", "foo.js", "foo.d.ts", "foo.d.js"],
            &[
                ("foo.js", "foo.ts"),
                ("foo.d.ts", "foo.ts"),
                ("foo.d.js", "foo.ts"),
            ],
        );
    }

    #[test]
    fn test_glob_child_pattern() {
        let patterns = patterns(&[("*.go", "${capture}_test.go, ${capture}.*.go")]);
        assert_nesting(
            &patterns,
            &["main.go", "main_test.go", "main.helper.go", "other.go"],
            &[("main_test.go", "main.go"), ("main.helper.go", "main.go")],
        );
    }

    #[test]
    fn test_multiple_wildcards_in_child_pattern() {
        let literal_patterns = patterns(&[("main.rs", "*.test.*")]);
        assert_nesting(
            &literal_patterns,
            &["main.rs", "a.test.rs", "test.rs", ".test.", "a.tes.t.rs"],
            &[("a.test.rs", "main.rs"), (".test.", "main.rs")],
        );

        let capture_patterns = patterns(&[("*.ts", "$(capture).*.js")]);
        assert_nesting(
            &capture_patterns,
            &["foo.ts", "foo.min.js", "foo.js", "bar.min.js"],
            &[("foo.min.js", "foo.ts")],
        );
    }

    #[test]
    fn test_parent_with_children_nests_transitively() {
        // `a.b.go` nests under `a.go` and `a.b.c.go` nests under both, so
        // transitively everything flattens under the root `a.go`.
        let patterns = patterns(&[("*.go", "${capture}.*.go")]);
        assert_nesting(
            &patterns,
            &["a.go", "a.b.go", "a.b.c.go"],
            &[("a.b.go", "a.go"), ("a.b.c.go", "a.go")],
        );
    }

    #[test]
    fn test_file_does_not_nest_under_itself() {
        // Each file claims the other, forming a cycle. Cycles resolve to no
        // nesting rather than an arbitrary winner.
        let patterns = patterns(&[("*.js", "${capture}.js, *.js")]);
        assert_nesting(&patterns, &["foo.js", "bar.js"], &[]);
    }

    #[test]
    fn test_mutually_claiming_files_resolve_quickly() {
        // Every `.d.ts` file matches `*.ts` and claims every other `.d.ts`
        // file. Exploring every path between them would never finish, so this
        // guards against regressing to path-based cycle detection.
        let patterns = patterns(&[("*.ts", "*.d.ts")]);
        let declaration_names: Vec<String> = (0..20)
            .map(|index| format!("type{index:02}.d.ts"))
            .collect();

        let mut names = vec!["index.ts"];
        names.extend(declaration_names.iter().map(String::as_str));
        let expected: Vec<(&str, &str)> = declaration_names
            .iter()
            .map(|name| (name.as_str(), "index.ts"))
            .collect();
        assert_nesting(&patterns, &names, &expected);
        for file_index in 1..names.len() {
            assert_eq!(patterns.nesting_parent_of(&names, file_index, ""), Some(0));
        }

        let cycle_only: Vec<&str> = declaration_names.iter().map(String::as_str).collect();
        assert_nesting(&patterns, &cycle_only, &[]);
        for file_index in 0..cycle_only.len() {
            assert_eq!(
                patterns.nesting_parent_of(&cycle_only, file_index, ""),
                None
            );
        }
    }

    #[test]
    fn test_invalid_and_empty_patterns_are_ignored() {
        let patterns = patterns(&[("*.rs", ""), ("*.ts", "${capture}.js")]);
        assert_nesting(
            &patterns,
            &["foo.rs", "foo.ts", "foo.js"],
            &[("foo.js", "foo.ts")],
        );
    }
}
