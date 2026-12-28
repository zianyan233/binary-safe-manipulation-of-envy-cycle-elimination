# The RAT-Degree of Envy-Cycle Elimination

[Zenodo DOI](https://doi.org/10.5281/zenodo.25707310)

**Independent AI-assisted preprint · 2026-12-28** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

For at least two agents and two goods, every stationary source choice with fixed item order has RAT-degree zero, even for binary values. A separate first recipient can change the answer. The paper distinguishes terminal cleanup conventions and does not classify arbitrary adaptive choices.

**Problem source:** [Eden Hartman, Erel Segal-Halevi and Biaoshuai Tao, ACM EC 2025, extended version, Open Question 5.2, page 11](https://arxiv.org/pdf/2502.18805v3). This is follow-up work, not a publication at the source venue.

## Verification

Lean checks nine conditional lemmas on source sets, retention, acyclic priority, induction and safe gains. Python enumerates small additive profiles, all legal rotations, all stationary source maps for three agents with three goods, and two-good exceptions. The paper proves the allocation invariants, witness constructions, timing cases and general theorems. The mechanism and full results are not formalized in Lean.

Not peer reviewed or formalized end to end. [Lean output](lean/axioms.log) · [Finite checks](verification/verify.log).

~~~sh
shasum -a 256 -c SHA256SUMS
./lean/verify.sh
python3 -I -B verification/verify.py
(cd paper && tectonic main.tex)
~~~

Copyright © 2026 Yuanhongde Wang (zianyan233). [All rights reserved; see terms](LICENSE).
