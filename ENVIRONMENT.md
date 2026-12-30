# Build environment and verification

## Toolchain

| Component | Recorded build |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` for `x86_64-w64-windows-gnu`, release commit [819816b2](https://github.com/leanprover/lean4/commit/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) |
| mathlib | [v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) |
| Python | CPython 3.12.14, standard library only |
| Compiler option | `-DElab.async=false` for the project modules |

Each project pins its own `lean-toolchain`. The root Python driver uses the selected compiler directly. The projects share an external mathlib installation. There is no package resolution step inside this repository.

## Building from a separate checkout

The following example uses Git, elan and Python from a shell in the supplement directory. Choose an unused sibling directory for the checkout. An existing mathlib v4.33.1 checkout with compiled dependencies also works.

```sh
git clone --branch v4.33.1 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib4-v4.33.1
(cd ../mathlib4-v4.33.1 && lake exe cache get)
python build.py --mathlib ../mathlib4-v4.33.1 --force
```

On Windows, an existing installation can be selected directly in PowerShell.

```powershell
python build.py --mathlib 'D:\mathlib4-v4.33.1' --force
```

The archived build used locally installed dependencies. The checkout's `lakefile.lean` and its saved upstream manifest matched the [release configuration](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/lakefile.lean) and [release manifest](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/lake-manifest.json) byte for byte. The active Lake manifest pointed to local package directories. Those directories contained no Git metadata. The revisions below describe the upstream release. The build manifests separately identify the configuration and active manifest used for the archived run.

| File | SHA-256 |
|---|---|
| `lakefile.lean` | `9618b4491ba2a0ce2edde2cd29a6ff12974ccec5b331773ad0ae679cbebbc857` |
| Release `lake-manifest.json` | `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03` |
| Active `lake-manifest.json` | `74b7b9144d7309cb231d21593bd1a267010f6da4a532f565c2c67fd8996e04bc` |

| Package | Release revision |
|---|---|
| plausible | [`b7eb3304aeae834b12dda98993a37f6a41f6f0bb`](https://github.com/leanprover-community/plausible/commit/b7eb3304aeae834b12dda98993a37f6a41f6f0bb) |
| LeanSearchClient | [`5f4d51b81cbd3f6b32b156bfad9056621a040404`](https://github.com/leanprover-community/LeanSearchClient/commit/5f4d51b81cbd3f6b32b156bfad9056621a040404) |
| importGraph | [`16f02aa7642864af59f1ff0e384a015994db9118`](https://github.com/leanprover-community/import-graph/commit/16f02aa7642864af59f1ff0e384a015994db9118) |
| proofwidgets | [`4be2e3d5087eeb272cf5a8853b8f9dd025ef5957`](https://github.com/leanprover-community/ProofWidgets4/commit/4be2e3d5087eeb272cf5a8853b8f9dd025ef5957) |
| aesop | [`3448c0bcc5ce01b2d1546e483ec3620e32df3d0e`](https://github.com/leanprover-community/aesop/commit/3448c0bcc5ce01b2d1546e483ec3620e32df3d0e) |
| Qq | [`92c15be17b7caf78c2ad767ec40f89052d908d81`](https://github.com/leanprover-community/quote4/commit/92c15be17b7caf78c2ad767ec40f89052d908d81) |
| batteries | [`4488d40d070b9700d4d5a6aa342f0d40c31b2a2d`](https://github.com/leanprover-community/batteries/commit/4488d40d070b9700d4d5a6aa342f0d40c31b2a2d) |
| Cli | [`6130a47896ce867c6a4a55373441e59e565bad0f`](https://github.com/leanprover/lean4-cli/commit/6130a47896ce867c6a4a55373441e59e565bad0f) |

## Direct imports

The [source comparison](evidence/direct-imports.tsv) lists every explicit external import in the project files and the kernel replay driver. For each of 70 mathlib and three Lean modules, the local source bytes give the same Git blob identifier as the file at the linked release revision. The separate SHA-256 column records the digest of those source bytes. This comparison covers the direct source files. Compiled external objects and transitive package revisions depend on the installation used to rebuild the project.

## Evidence

[The build driver](lean_project.py) orders the modules by their local imports. The search path starts with each project's own output directory. For the bridge it then includes the singleton and main outputs, in that order. The remaining entries are mathlib and its packages. The bridge checks the transitive parent imports for shadowed names. A source change, a changed direct dependency or a failed object or log hash check causes the affected module to be rebuilt. The `--force` flag rebuilds every project module.

[The verifier](lean_verify.py) checks the full source closure, the inputs recorded for each compiler invocation, diagnostics and the correspondence between requested declarations and compiler output. Each `evidence/` directory contains the following files.

| File | Contents |
|---|---|
| `build_manifest.json` | Compiler version and command, configuration digests, source and object hashes, direct dependency hashes, log hashes and replay inputs. |
| `logs/` | Module output. A silent module may omit an empty archived file if its recorded digest is the SHA-256 of the empty string. |
| `types.txt` and `declarations.tsv` | Indexed types, their actual axiom dependencies and a lookup from declaration to module. |
| `explicit-types.txt` | Selected signatures printed with full names, universes, implicit arguments and proof arguments. |
| `definitions.txt` | Lean's output for the core definitions and structures. |
| `replay.log` and `verification.txt` | Kernel replay and verification totals. |

The final audit in each project rejects local axiom declarations and unexpected dependencies in every theorem constant. Its count includes private and compiler-generated theorems. Different files can generate the same equation lemma. [Replay.lean](Replay.lean) checks matching headers, replays a representative of each name with Lean's own kernel and separately replays every different proof body under its original name. The initial environment contains only external imports. Lean's replay routine skips unsafe and partial auxiliary declarations. The driver rejects any skipped theorem. Bridge replay includes the local parent closure, so summing its replay count with both parent counts would count some theorems twice.

The `--published` check inspects archived evidence and reruns the examples using Python. A new kernel check requires a Lean build. Local object hashes and timings can vary across installations. The local verifier uses the objects and logs from the same run. The repository ships no compiled Lean objects.
