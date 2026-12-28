# Lean 4 formalization

Use Lean **4.33.1** as pinned in [lean-toolchain](lean-toolchain) and a compatible mathlib 4.33.1 checkout with compiled oleans. The evidence in this repository was checked with the Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The local mathlib used for validation was a release directory without Git metadata. Python 3.10 or newer is used for the build driver.

From this directory, with the Lean binary on PATH, run the following after replacing the example path with your built mathlib checkout.

~~~sh
python build.py --mathlib "/path/to/mathlib4"
python verify.py
~~~

If needed, pass `--lean "/path/to/lean"` explicitly. The default targets are `MSSRepeatedMenu`, `MSSConvexCriterion`, and `MSSQuotientPath`. Their dependency closure includes 51 source modules. The build writes local outputs to `_build/`.

To verify that the repository sources match the published evidence without compiling, run `python verify.py --published`. The published logs report 163 audited declarations. The allowed kernel dependencies are `propext`, `Classical.choice`, and `Quot.sound`. See the [theorem map](../THEOREM_MAP.md) for the exact mathematical scope.
