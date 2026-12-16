# Contributing proofs

## Add a claim

1. Write the precise statement first. Include all sign, domain, regularity and nonzero-denominator conditions. Represent scientific assumptions with explicit hypotheses or structure fields.
2. Put definitions in `Proofs/Model.lean` or a subject module. Put results in `Proofs/<Subject>.lean` and give public declarations a short explanation with the paper reference.
3. Import the section from `Proofs.lean`. Keep the dependency order acyclic. Use small Mathlib imports where possible.
4. Add a row to [the claim index](docs/Theorems.md). Distinguish assumptions, definitions, proved consequences and claims outside the formalization.
5. Include an exact example and a boundary case in `Tests/Examples.lean`. Explain what breaks if an important hypothesis is removed.

Run from this folder after installing the dependencies described in the [README](README.md).

```sh
lake build
lake env lean Tests/Audit.lean
```

Keep theorem statements in the library. The audit checks declarations in the imported `Proofs` modules, including generated declarations. Its count can exceed the number of named results in the paper. Test files are compiled separately.

## Review a change

- Compare quantifiers, signs, units and equality cases with the manuscript.
- Check whether a new hypothesis assumes part of the desired conclusion.
- Describe changes to assumptions or scientific scope in the pull request.
- Keep compiler and dependency upgrades separate from changes to the mathematics. Update the toolchain, Mathlib revision and lockfile together in an isolated checkout.

## Before release

- Identify the paper version, authors and public reference. Remove example text, proofs and tests that no longer apply.
- Review the [claim index](docs/Theorems.md) against the final manuscript. Include limitations and any results checked only in special cases.
- Inspect the files to be published with `git status --short` and `git ls-files`. Check for unpublished drafts, private data, credentials and machine-specific links. Ignored files may still be included if you zip a working folder.
- Verify that the license and acknowledgements cover the materials you intend to distribute. Keep the template license with the distributed code.
- Build and audit a clean checkout. Tag the exact commit corresponding to the manuscript version and record that tag in the paper.
