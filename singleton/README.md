# Singleton reports

Use Lean 4.33.1, a built mathlib 4.33.1 checkout, and Python 3.10 or later. Run these commands in this directory.

~~~sh
python build.py --mathlib "/path/to/mathlib4"
python verify.py
~~~

The default target is MSSFreeOne, which imports MSSRawSix and MSSRoute. It imports the full singleton project. The five-question proof counts distinct directed trades before grouping equal thresholds. It constructs a shared gain vector and permits a separate initial sign for each payment row. Pass `--lean /path/to/lean` to select the compiler and `--force` to rebuild all local modules. The build uses its own output directory and reads mathlib without modifying it. Run `python verify.py --published` to compare sources with archived evidence without compiling.

## Appendix F

[MSSRawSix](MSSRawSix.lean) works with six directed trades on any three distinct goods. It normalizes the six thresholds and proves a least query count on the same report space as the five-question lower bound. [MSSFreeOne](MSSFreeOne.lean) preserves gain comparisons and ties, then shifts every gain by the same nonnegative constant to control the first two loss secants. Each row chooses its own initial sign.

## Appendix H

[MSSRanked](MSSRanked.lean) assigns ranks to the single-row network and implements the direct feedback update. [MSSStopped](MSSStopped.lean) applies the first-zero construction to the actual focal curvature rows and proves feasibility and first-sign compatibility throughout the path. [MSSIntegrated](MSSIntegrated.lean) handles the critical configurations, including double rows, and returns a fit on the original dataset. [MSSRoute](MSSRoute.lean) derives the two exact common-start budgets and checks selected project dependencies in the elaborated proofs. The checks require the ranked, feedback, first-zero and double-row branches and reject the earlier common lower bound and exact minimum theorems. The fixed-sign bound, normal form, zero-order case and open attainment results are shared by both proofs.

## Reading the results

In MSSBudget and MSSGap, false selects a fixed positive start and true selects an unknown common start. Every question has a separate support index. Equal thresholds in a row impose equal gains. The first assigned sign counts even at a zero difference. The lower bounds apply directly to ordered-field reports. The upper bounds for a real subfield use rational coordinates inside the open boxes. The real completion proof identifies the minimum after projecting complete tables back to the observed support.

The Kodd and JetLegacy directories contain the local dependencies reused from the author's earlier Lean proofs. The build manifest records source and object hashes, including reused objects. The [audit](evidence/types.txt) records the selected types and axiom reports. See the [concordance](../THEOREM_MAP.md) for the scope of each result.
