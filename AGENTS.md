# AGENTS.md

Repository guidance for coding agents working on SPARK 2014.

## Project

- GitLab project: `eng/spark/spark2014`

## Issue Conventions

- Use `mr/<author>/<issue>-<topic>` for an issue branch and
  `testsuite/gnatprove/tests/<issue>__<topic>/` for its regression test.
- Use a descriptive commit subject. Put the issue on the final line of the
  commit body as `Issue: eng/spark/spark2014#<issue>`, separated from preceding
  text by a blank line. For example, issue 1645 uses
  `Issue: eng/spark/spark2014#1645`.
- Use `no-issue-check` as the final line instead if the change is trivial and
  cannot be attributed to an issue.

## Build And Test

Assume the environment is already set up.

- Build and install with `make` and `make install-all`.
- The gnatprove testsuite does not rebuild tools automatically. Re-run `make`
  and `make install-all` before testing source changes.
- Before big test runs or expensive proof-session/baseline regeneration,
  finish the edits and formatting, present the diff for the user's validation,
  and wait for approval. Keep preliminary checks short so the user can review
  the changes before expensive validation begins.
- That review is a checkpoint before expensive runs, not a separate approval
  requirement for writing expected output. Once a run is authorized, inspect
  its results and generate the corresponding baselines without asking again.
  Short targeted tests and their baselines can be completed without this
  checkpoint unless the user requests otherwise.
- Run tests once, inspect output diffs, then use `update-expected-outputs` for
  intended changes; do not rerun with `--rewrite`. Include new tests' `test.out`
  baselines in the completed change.
- Run tests from `testsuite/gnatprove/` with `./run-tests`.
- Useful test commands:
  - `./run-tests <test_name1> <test_name2> ...`
  - `./run-tests -j8`
  - `./run-tests --disc=large` to also run tests marked as large (skipped by
    default)
  - `./run-tests <test_name> -d temp` to keep the generated work directory for manual inspection
- Do not start multiple `./run-tests` processes concurrently, instead pass all
  test names to a single `./run-tests` invocation and use the parallelism flag
  `-j<number>`.

## Relevant Areas

- `src/gnatprove/`: main verification driver
- `src/flow/`, `src/spark/`, `src/why/`: analysis and Why3 translation
- `gnat2why/`: Ada-to-Why3 translator
- `why3/`: Why3 submodule with SPARK-specific changes
- `testsuite/gnatprove/tests/`: regression tests
- `docs/`: user and reference documentation
- `include/`: checkout of SPARKlib

## Developer Documentation

- `docs/develguide/` is the developer documentation for GNATprove internals.
- Before deciding whether or how to document a change, read "Purpose and
  Organization" in `docs/develguide/index.rst`, including "What to Document"
  and "Maintaining the Guide". Its design-focused scope governs additions.
- Before changing behavior or architecture in `src/gnatprove/`, `gnat2why/`,
  `src/flow/`, `src/spark/`, `src/why/`, or `why3/`, read the relevant page(s)
  in `docs/develguide/`.
- Start with the mapped page in `docs/develguide/` and only read additional
  pages when the change clearly crosses subsystem boundaries or the mapped page
  points elsewhere.
- Update the guide when a change alters its architectural explanation, design
  rationale, soundness constraints, or a documented workflow. Routine fixes,
  implementation details, and regression tests often need no guide update.
  Keep implementation explanations beside the code and use the User's Guide,
  Reference Manual, or tooling documentation when those are the proper home.
- Add a section or page only when there is a useful design explanation within
  the guide's scope. Follow the chapter map in `docs/develguide/index.rst` and
  link any new page there.

### Developer Guide Routing

- `src/gnatprove/`: `docs/develguide/tool_structure.rst`
- `gnat2why/` general pipeline: `docs/develguide/tool_structure.rst`
- Legality rules and marking: `docs/develguide/legality_checking.rst`
- Flow analysis: `docs/develguide/flow_analysis.rst`
- Generated globals: `docs/develguide/gg.rst`
- Ownership and borrow checking: `docs/develguide/ownership_checking.rst`
- Ada to Why3 translation: `docs/develguide/translation_why3.rst`
- `gnatwhy3/` and prover pipeline: `docs/develguide/gnatwhy3.rst`
- Counterexamples, RAC, and model handling:
  `docs/develguide/counterexamples.rst`
- Explanations for unproved checks and related interaction:
  `docs/develguide/tool_interaction.rst`
- GNAT Studio integration: `docs/develguide/gps_integration.rst`

## Test Conventions

- Tests live in `testsuite/gnatprove/tests/<test_name>/`.
- `test.out` stores expected output; `test.yaml` or `test.py` customize execution.
- Prefer no `test.yaml` or `test.py` when the default test driver is sufficient.
  Add configuration only for a concrete requirement of the regression, and
  prefer `test.yaml` over `test.py` when YAML can express it.
- Keep configuration minimal. Do not add options such as disabling
  counterexamples or `--output-header` without a test-specific reason; options
  used for ad hoc proof runs, including skill defaults, are not requirements
  for regression test configuration.
- Tests with `__flow` in the name run flow analysis; most others run proof.
- `ug__` tests mirror User's Guide examples and use fixed commands.
- Most tests don't need a ".gpr" file - the test harness creates one.
- Manual repro usually uses `test.gpr` inside the kept temporary directory.

## Ada Conventions

- Comments start with a capital letter.
- Multi-line comments end with a period; single-line comments do not.
- Each subprogram definition should keep its header comment box.
- Do not add `--  Start of processing for <Name>` comments before `begin`.
- Use `???` for TODOs, open questions, or follow-up work.
- Prefer clear names over purpose-based or type-repeating names.
- Prefer `for Elt of Container loop` over iterator-plus-`Element` patterns.
- Avoid double lookups on containers; use cursors when needed.
- Use `with P; use P;` by default unless qualification is needed to resolve ambiguity.
