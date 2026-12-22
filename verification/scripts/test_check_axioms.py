"""Tests of check_axioms.py: which Lean outputs it accepts for a given Axioms.lean.

Usage: python3 -I -m unittest discover -s verification/scripts -p 'test_*.py' -v
       (from the repository root; `make test-scripts` in verification/ does the same)

They need no Lean: the outputs below are the text Lean 4.35 prints. Each test runs the script
as the Makefile does, with Axioms.lean as its argument and Lean's output on stdin.
"""
import os
import subprocess
import sys
import tempfile
import unittest

SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "check_axioms.py")


def report(name, *axioms):
    """What Lean prints for `#print axioms` when the declaration is called `name`."""
    if not axioms:
        return f"'{name}' does not depend on any axioms\n"
    return f"'{name}' depends on axioms: [{', '.join(axioms)}]\n"


class CheckAxioms(unittest.TestCase):
    def run_script(self, source, output):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "Axioms.lean")
            with open(path, "w", encoding="utf-8", newline="") as file:
                file.write(source)
            return subprocess.run([sys.executable, "-I", SCRIPT, path], input=output,
                                  capture_output=True, text=True, encoding="utf-8")

    def accepts(self, source, output, theorems):
        result = self.run_script(source, output)
        self.assertEqual(result.stdout, f"{theorems} theorems, only standard axioms\n")
        self.assertEqual((result.returncode, result.stderr), (0, ""))

    def rejects(self, source, output, *messages):
        """The script must fail with these messages: a crash would also exit with 1."""
        result = self.run_script(source, output)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertNotIn("only standard axioms", result.stdout)
        lines = (result.stdout + result.stderr).splitlines()
        for message in messages:
            self.assertIn(message, lines)


class Reports(CheckAxioms):
    def test_one_theorem(self):
        self.accepts("#print axioms A\n", report("A"), 1)
        self.accepts("#print axioms A\n", report("A", "propext"), 1)

    def test_several_theorems(self):
        source = "import M\n\n#print axioms A\n\nopen N\n\n#print axioms B.spec\n#print axioms C\n"
        self.accepts(source,
                     report("A", "propext", "Classical.choice", "Quot.sound")
                     + report("N.B.spec") + report("N.C", "propext", "Quot.sound"), 3)

    def test_wrapped_list(self):
        name = "a_theorem_whose_name_is_so_long_that_the_list_does_not_fit_in_the_line"
        wrapped = f"'{name}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound"
        self.accepts(f"#print axioms {name}\n#print axioms B\n", wrapped + "]\n" + report("B"), 2)
        self.rejects(f"#print axioms {name}\n#print axioms B\n",
                     wrapped + ",\n M.other]\n" + report("B"),
                     f"non-standard axioms: {name}: M.other")

    def test_name_with_a_prime(self):
        self.accepts("#print axioms A'\n#print axioms A''\n",
                     report("A'", "propext") + report("A''"), 2)

    def test_name_with_the_word_error(self):
        self.accepts("#print axioms error_of_long\n", report("error_of_long"), 1)

    def test_non_standard_axiom(self):
        for axiom in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler",
                      "A._native.native_decide.ax_1_1", "M.custom"):
            with self.subTest(axiom):
                self.rejects("#print axioms A\n#print axioms B\n",
                             report("A", "propext", axiom, "Quot.sound") + report("B"),
                             f"non-standard axioms: A: {axiom}", "2 theorems, CHECK FAILED")

    def test_lean_error(self):
        error = "Axioms.lean:2:14: error(lean.unknownIdentifier): Unknown constant `B`"
        self.rejects("#print axioms A\n", report("A") + error + "\n",
                     f"unexpected output: {error}")
        self.rejects("#print axioms A\n#print axioms B\n", report("A") + error + "\n",
                     f"unexpected output: {error}", "missing report: B (line 2)")

    def test_unexpected_output(self):
        for line in ("Axioms.lean:3:8: warning: declaration uses `sorry`",
                     "'A' depends on axioms: []",
                     "'A' depends on axioms: [propext",
                     "'A' depends on something else"):
            with self.subTest(line):
                self.rejects("#print axioms A\n", report("A") + line + "\n",
                             f"unexpected output: {line}")


class Inventory(CheckAxioms):
    def test_empty(self):
        message = "no #print axioms directives found"
        self.rejects("", "", message, "0 theorems, CHECK FAILED")
        self.rejects("import M\n\nopen N\n", "", message)
        self.rejects("import M\n", report("A"), message, "unexpected report: A")

    def test_no_reports(self):
        self.rejects("#print axioms A\n", "",
                     "expected 1 axiom reports, got 0", "missing report: A (line 1)")

    def test_missing_report(self):
        self.rejects("#print axioms A\n#print axioms B\n#print axioms C\n",
                     report("A") + report("C"),
                     "expected 3 axiom reports, got 2", "missing report: B (line 2)")

    def test_substituted_report(self):
        self.rejects("#print axioms A\n", report("B"),
                     "missing report: A (line 1)", "unexpected report: B",
                     "first mismatch: line 1 lists A, got B")

    def test_name_that_only_ends_the_same(self):
        self.rejects("open N\n#print axioms spec\n", report("M.spec"),
                     "missing report: N.spec (line 2)", "unexpected report: M.spec")
        self.rejects("#print axioms A.spec\n", report("spec"), "unexpected report: spec")

    def test_duplicated_report(self):
        self.rejects("#print axioms A\n#print axioms B\n", report("A") + report("A"),
                     "missing report: B (line 2)", "reported 2 times: A")

    def test_extra_report(self):
        self.rejects("#print axioms A\n", report("A") + report("B"),
                     "expected 1 axiom reports, got 2", "unexpected report: B")

    def test_order(self):
        self.rejects("#print axioms A\n#print axioms B\n", report("B") + report("A"),
                     "first mismatch: line 1 lists A, got B")

    def test_duplicated_directive(self):
        self.rejects("#print axioms A\n#print axioms A\n", report("A") + report("A"),
                     "reported 2 times: A")
        self.rejects("#print axioms N.A\nopen N\n#print axioms A\n", report("N.A") + report("N.A"),
                     "reported 2 times: N.A")

    def test_ambiguous_identifier(self):
        # Lean prints a report for each declaration that the identifier may stand for.
        self.rejects("open M\nopen N\n#print axioms A\n", report("N.A") + report("M.A"),
                     "expected 1 axiom reports, got 2")


class Scopes(CheckAxioms):
    def test_same_short_name(self):
        for separator, line in ((" ", 1), ("\n", 2)):
            source = "".join(f"open {n} in{separator}#print axioms spec\n" for n in ("Foo", "Bar"))
            with self.subTest(source):
                self.accepts(source, report("Foo.spec") + report("Bar.spec"), 2)
                self.rejects(source, report("Foo.spec") + report("Foo.spec"),
                             "reported 2 times: Foo.spec")
                self.rejects(source, report("Bar.spec") + report("Foo.spec"),
                             f"first mismatch: line {line} lists spec, got Bar.spec")

    def test_open_several(self):
        source = "open A\nopen B.C\nopen D\n#print axioms x\n#print axioms y\n#print axioms z\n"
        self.accepts(source, report("A.x") + report("B.C.y") + report("D.z"), 3)
        self.rejects(source, report("A.x") + report("C.y") + report("D.z"),
                     "missing report: A.y or B.C.y or D.y (line 5)")
        for name in ("A.x", "B.x"):
            self.accepts("open A in open B in\n#print axioms x\n", report(name), 1)
        for line in ("open A B", "open A B in", "open A in open B C in"):
            with self.subTest(line):
                self.rejects(f"{line}\n#print axioms x\n", report("B.x"),
                             f"line 1: unsupported command: {line}")

    def test_open_in_names_the_namespace(self):
        source = "open A\n\nopen B in\n#print axioms x\n"
        self.accepts(source, report("B.x"), 1)
        self.rejects(source, report("A.x"), "missing report: B.x (line 4)")
        self.rejects(source, report("x"), "missing report: B.x (line 4)")

    def test_open_in_lasts_one_command(self):
        source = "open A in\n#print axioms x\n#print axioms y\n"
        self.accepts(source, report("A.x") + report("y"), 2)
        self.rejects(source, report("A.x") + report("A.y"), "missing report: y (line 3)")

    def test_open_in_without_a_command(self):
        for end in ("open A in", "open A in\n", "open A in open B in\n", "open A in\n\n-- End.\n"):
            with self.subTest(end):
                self.rejects(f"#print axioms x\n{end}", report("x"),
                             "dangling open ... in at end of file")

    def test_root_only_when_nothing_is_open(self):
        # Lean prefers a declaration called `x.spec` to the `A.x.spec` of an open namespace.
        self.accepts("#print axioms x.spec\nopen A\n", report("x.spec"), 1)
        self.rejects("open A\n#print axioms x.spec\n", report("x.spec"),
                     "missing report: A.x.spec (line 2)", "unexpected report: x.spec")

    def test_full_name(self):
        for source in ("open L.A\n#print axioms L.B.x\n", "open L.A in\n#print axioms L.B.x\n"):
            with self.subTest(source):
                self.accepts(source, report("L.B.x"), 1)
                self.rejects(source, report("L.A.L.B.x"), "missing report: L.B.x (line 2)")
        self.accepts("open L.A\n#print axioms L\n#print axioms Lx.y\n",
                     report("L.A.L") + report("L.A.Lx.y"), 2)

    def test_namespace(self):
        # Lean prints the axiom `N.propext` as `propext` here.
        self.rejects("namespace N\n#print axioms x\nend N\n", report("N.x", "propext"),
                     "line 1: unsupported command: namespace N")

    def test_open_before_another_command(self):
        # Lean ends the names of an `open` at a keyword, which starts the next command.
        for line in ("open A namespace N", "open A end N", "open A set_option autoImplicit true",
                     "open A open B in #print axioms x", "open A namespace N in"):
            with self.subTest(line):
                self.rejects(f"#print axioms A\n{line}\n", report("A"),
                             f"line 2: unsupported command: {line}")
        self.rejects("open A namespace N\n#print axioms x\n", report("N.x", "propext"),
                     "line 1: unsupported command: open A namespace N")

    def test_open_ends_with_its_section(self):
        for name in ("", " S", " S.T"):
            source = f"section{name}\nopen A\n#print axioms x\nend{name}\n#print axioms y\n"
            with self.subTest(source):
                self.accepts(source, report("A.x") + report("y"), 2)
                self.rejects(source, report("A.x") + report("A.y"), "missing report: y (line 5)")

    def test_nested_sections(self):
        source = "section\nopen A\nsection S.T\n#print axioms x\nend S.T\nend\n#print axioms y\n"
        self.accepts(source, report("A.x") + report("y"), 2)
        self.rejects(source, report("x") + report("y"), "missing report: A.x (line 4)")

    def test_unsupported_command(self):
        for line in ("open scoped A", "open A hiding x", "open A (x)", "open A renaming x → y",
                     "open scoped A in #print axioms x", "export A (x)", "#eval 1", "end",
                     "theorem t : True := trivial", "set_option autoImplicit true",
                     "#print axioms", "#print axioms x y", "#print x", "open",
                     "open A #print axioms x", "open A #eval 1", "import M #eval 1",
                     "open A theorem t : True := trivial"):
            with self.subTest(line):
                self.rejects(f"#print axioms A\n{line}\n", report("A"),
                             f"line 2: unsupported command: {line}")
        self.rejects("open A in\nopen B\n#print axioms x\n", report("x"),
                     "line 2: unsupported command: open B")


class Comments(CheckAxioms):
    def test_directives_in_comments(self):
        source = """\
/-! Header with `#print axioms`.
#print axioms Fake.one
#print axioms Fake.two -- not a line comment in here -/
-- #print axioms Fake.three
-- /- this opens nothing
#print axioms A -- #print axioms Fake.four
/- before -/ #print axioms B /- after -/
/- the end --/
#print axioms C
"""
        self.accepts(source, report("A") + report("B") + report("C"), 3)
        self.rejects(source, report("A") + report("B") + report("C") + report("Fake.one"),
                     "unexpected report: Fake.one")
        self.rejects(source, report("A") + report("B"), "missing report: C (line 9)")

    def test_only_comments(self):
        self.rejects("-- #print axioms A\n/- #print axioms B -/\n", "",
                     "no #print axioms directives found")

    def test_scopes_in_comments(self):
        self.rejects("/- open A -/\n-- open A\n#print axioms x\n", report("A.x"),
                     "missing report: x (line 3)")

    def test_comment_before_the_directive(self):
        self.accepts("open A in\n-- About x.\n/- More. -/\n#print axioms x\n", report("A.x"), 1)

    def test_doc_comments(self):
        # Lean itself reports an error for a `/-- -/` with no declaration after it.
        for comment in ("/-! doc -/", "/-- doc -/", "/-!-/", "/---/", "/-! a -- b -/", "/- -- -/"):
            with self.subTest(comment):
                self.accepts(f"{comment}\n#print axioms A\n", report("A"), 1)

    def test_unterminated_comment(self):
        for comment in ("/- #print axioms B", "/-/", "/--/", "/-!/"):
            with self.subTest(comment):
                self.rejects(f"{comment}\n#print axioms A\n", report("A"), "unterminated comment")

    def test_nested_comment(self):
        # Lean runs the `namespace` of the first one: `/-/-` opens only one comment.
        for source in ("/-/- a -/ namespace N -- -/\n#print axioms x\n",
                       "/- outer /- inner -/ -/\n#print axioms x\n",
                       "/-! outer /- inner -/ -/\n#print axioms x\n",
                       "/-!/- a -/ -/\n#print axioms x\n"):
            with self.subTest(source):
                self.rejects(source, report("x", "propext"), "nested comment")

    def test_line_comment_at_the_start_of_a_doc_comment(self):
        # Lean skips the first `-/`, which is in a line comment. After `/-!` it then runs the
        # `namespace`.
        for start in ("/-! -- -/", "/-!-- -/", "/-!\n\n  -- -/", "/-- -- -/", "/----/"):
            with self.subTest(start):
                self.rejects(f"{start}\nsection\n-- -/ namespace N\n#print axioms x\n",
                             report("x", "propext"), "line comment at the start of a doc comment")

    def test_carriage_return(self):
        # Lean ends a line comment at `\n` only, so the `/-` is in it and the `namespace` is not.
        self.rejects("-- a\r/-\nnamespace N\n-- -/\n#print axioms x\n", report("x", "propext"),
                     "line 2: unsupported command: namespace N")
        self.accepts("-- a\r\n#print axioms x\r\n", report("x"), 1)


if __name__ == "__main__":
    unittest.main()
