# Source history and attribution

This proof is a derivative development. The upper bound and the new local estimates form the contribution under study. No claim is made to have invented the underlying winding method, found the 9/8 lower example, or written the entire Lean library anew.

## Sources

* The definition of $C_{95}$ follows [problem 95a](https://github.com/teorth/optimizationproblems/blob/94959b2d7d760d90b6c191120364413267e689b4/constants/95a.md). The original sequence parameter and crossing reduction are due to [Schrijver, Seymour and Winkler](https://homepages.cwi.nl/~lex/files/ring.ssw.pdf).
* The original starting source tree for the upper proof is Jiarui Xu, [A 249/200 rounding bound for ring loading](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7), commit `1afd7f6fb730e2bd20ca6e2954052c04d800def7`, [replay/proof/C95](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7/replay/proof/C95). The code here relies on that development directly. Xu supplied the winding method, including the orientation test, estimates for the odd cycles, the use of two moving tests and their interpolation, and the argument at a terminal exit.
* Xu in turn adapted Jing Qian's [upper bound of 19999/16000](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee), commit `0e56915bec39fc3b897e75741e1ed1579b70dfee`. The two references, common rules, splice tests and odd-cycle strategy have this origin. The [MIT licence from the upstream proof directory](https://github.com/kryptonite309/ring-loading-249-200/blob/1afd7f6fb730e2bd20ca6e2954052c04d800def7/replay/proof/LICENSE) and its copyright notice are reproduced in [LICENSE](../LICENSE). Existing in-file notices are retained.
* The [twelve-pair example](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12#issuecomment-6147523981) is due to Karl Däubel. The 9/8 bound had already been obtained by [Maks23](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12). Xu's [interval formalization](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7/replay/interval) gave a precedent for checking this example, the infimum and its attainment.

## Changes since [the 239/192 version](https://github.com/exusiaiwei/ring-loading-239-192/tree/13e72e0d21b209191c4182682856bbe8d29f1882)

This proof extends the Q=48 archive through a local intermediate proof at Q=47. In C95, the files `Routing`, `Sec2_Splices`, `TurnFinal`, `TurnFoldWalk`, `TurnStraddle` and `TurnWalk` match the archived version byte for byte. The other changes implement the Q=46 estimates. In particular, `TurnTranslate` uses a continuation argument with a neighboring prefix, `TurnGap` distinguishes three allowances for adjacent pairs, and `TurnInputs` and `TurnSuffix` allow the two individual errors to differ. The lower witness and rounding reduction are unchanged.

## Changes relative to Xu

* Unchanged files under `C95/` are `Routing`, `Sec2_Splices`, `TurnFinal`, `TurnFoldWalk` and `TurnWalk`.
* The other inherited files were adapted to the new constants and bounds. In particular `Sec3_4_Lift` changes the short-row proof, the endpoint lifting argument, local real comparisons and separation estimates. `Sec5_OddCycles` adapts the descent argument. Several `Turn*` files change the winding margins, the calibration of the two test families and their transport estimates. The inherited scaffolding accounts for most of the lines in this directory.
* Our Q=48 `TurnShortEdges` file couples the two endpoint deficits. `TurnExitSteps` uses additional information available at a genuine exit. `Interval` implements an endpoint enumeration for the lower bound and a finite-violations proof of attainment. The separate Challenge, Solution and audit files specify and check the exported theorems.
* The change can be inspected with `git diff --no-index path/to/upstream/replay/proof/C95 C95` at the pinned revision. For a mathematical guide see [notes/proof.md](proof.md).

## Research process

Zichao Wei directed an exploratory AI4Math project. OpenAI Codex (GPT-6) selected this problem, read the existing sources, explored related restricted cases, developed the changes to the estimates, adapted the Lean code, ran the checks and drafted this material. Xu reports assistance from ChatGPT in [the source manuscript](https://github.com/kryptonite309/ring-loading-249-200/blob/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper/verification.tex#L147-L155). Qian's AI disclosure is recorded on the [catalogue page](https://github.com/teorth/optimizationproblems/blob/94959b2d7d760d90b6c191120364413267e689b4/constants/95a.md#contribution-notes).

The local kernel runs test one formal derivation. They do not establish priority, third-party endorsement or human review of the interpretation. The restricted lattice and fixed-length explorations are independent of this proof.
