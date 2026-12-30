# A common report interface

This project relates the [bundle report](../formalization/MSSReport.lean) to the [ordered singleton data](../singleton/Kodd/OrderedReport.lean). It also connects critical reports to the labelled incidences of Appendix H. All three source directories are built in place by [the root driver](../build.py).

| File | Role |
|---|---|
| [MSSSignLink](MSSSignLink.lean) | Equivalence of the two sign alphabets, the switch counts and the prescribed first label. |
| [MSSAnswerLink](MSSAnswerLink.lean) | One record per physical question, sorting and grouping of observations, shared heights at ties. |
| [MSSBehaviorLink](MSSBehaviorLink.lean) | Fixed, common and independent starts for the same gains. Feasible matrices and actual utility. |
| [MSSArcLink](MSSArcLink.lean) | Translation in both directions on singleton supports. Counts and attainable orders are preserved. |
| [MSSLinkedResults](MSSLinkedResults.lean) | Completion by projection, the sharp discrepancy and the six-question minimum. |
| [MSSPolicyLink](MSSPolicyLink.lean) | All-grid conditions and pointwise lower bounds, including the unconditional three-trade case. |
| [MSSOpenLink](MSSOpenLink.lean) | Open subsets of threshold space and a common high-order witness on each attaining box. |
| [MSSCycleLink](MSSCycleLink.lean) | The cycle condition after merging tied gains. |
| [MSSNumberLink](MSSNumberLink.lean), [MSSEdgeLink](MSSEdgeLink.lean), [MSSIncidenceLink](MSSIncidenceLink.lean) | Relabelling the focal row, recovering every outside trade and counting the resulting structural family. |

In `Pinned D s k α`, `s = true` denotes the positive sign. In `Orders D b`, `b = true` allows either common sign and `b = false` requires the positive sign. In `FreeOrders` the signs may vary by payment good. A complete extension in `Projected` retains all observed answers and may choose new gains.

The terminal module [MSSLinkAudit](MSSLinkAudit.lean) checks the declarations defined here. Parent projects run their own axiom scans. The kernel replay includes all parent modules used in the bridge.

## Checking this project

Use the [root build](../README.md#reproduction) for all three projects. The bridge needs the two verified parent builds. From this directory, the following commands compile the project and check its local outputs.

```sh
python build.py --mathlib "/path/to/mathlib4" --force
python verify.py
```

Run `python verify.py --published` to inspect the archive with Python. [Declaration index](evidence/declarations.tsv) · [Types and axioms](evidence/types.txt) · [Explicit types](evidence/explicit-types.txt) · [Definitions](evidence/definitions.txt) · [Kernel replay](evidence/replay.log) · [Verification](evidence/verification.txt)
