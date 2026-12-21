# A 229/184 upper bound for the ring loading constant

**Zichao Wei · 17 December 2026 · Lean 4.36.0**

[中文说明和核对页](notes/核对.md)

For the Schrijver–Seymour–Winkler sequence constant in [problem 95a](https://github.com/teorth/optimizationproblems/blob/main/constants/95a.md), the result is

$$
\frac98 \le C_{95} \le \frac{229}{184}
       = \frac54-\frac1{184}.
$$

The upper bound decreases [Jiarui Xu's 249/200](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7) by $1/2300$. It is $1/4416$ below the earlier [239/192 archive](https://github.com/exusiaiwei/ring-loading-239-192/tree/13e72e0d21b209191c4182682856bbe8d29f1882). Both upper estimates apply at every length with arbitrary real splits. The lower bound is known. The value of the constant remains open.

## What one choice must accomplish

For any finite list of nonnegative real pairs $(u_i,v_i)$ with $u_i+v_i\le1$, choose $z_i\in\{-u_i,v_i\}$. With $S_k=\sum_{i=1}^k z_i$ and $S_0=0$, a single word of choices satisfies

$$
\max_{0\le k\le m} |2S_k-S_m|\le\frac{229}{184}.
$$

There is a useful geometric picture. Move the entire walk down by $S_m/2$. Its endpoints are now opposites. The cost is twice the greatest distance from zero along that translated walk. In particular we need to control the intermediate vertices as well as the final sum.

On an undirected cycle, each demand has two possible arcs. A fractional routing sends $u_i$ down one arc and $v_i$ down the other. Rounding the whole demand onto one arc changes its load there by $v_i$ or $-u_i$ and gives the opposite change on the other arc. If each demand has size at most $D$, there exists a rounding for which **every edge** gains at most $(229/184)D$ over its own fractional load. The starting routing can be arbitrary.

## Read the statements

[Challenge.lean](Challenge.lean) imports only Mathlib. [Solution.lean](Solution.lean) gives direct proofs with the same names and types.

| Declaration in RingLoading | What is checked |
| --- | --- |
| `discrepancy_bound` | All lengths including zero, all real splits, all cuts including both endpoints. |
| `round_edges` | All demands are preserved, unsplit and nonnegative. One routing works on every edge. The first arc uses the half-open interval $[s_i,t_i)$ with $s_i<t_i$. |
| `catalogue_interval` | For the set defined in full with $m\ge1$, the infimum is a minimum, lies in $[9/8,229/184]$, and the arithmetic improvement is $1/2300$. |

The sequence result includes the empty word. In the routing theorem the endpoints of each demand must be distinct and are listed in increasing order. Zero demands and $D=0$ are allowed. The result gives existence without a running time guarantee. Novelty beyond the cited comparisons is unknown.

The two endpoint cuts give the same absolute discrepancy. Indexing the sequence by `Fin m` makes the prefix of length $k$ use indices strictly below $k$.

## What changed in the proof

This work adapts [Xu's Lean development](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7/replay/proof), itself based on [Jing Qian's two-reference argument](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee). Most of the proof architecture and much of the source come from these authors. See [provenance](notes/provenance.md) for the division of work.

The target is 229 for maximum demand 184. The proof uses two walks near the edges of a strip and a family of test walks with nearby starting points. It compares prefixes and suffixes of these walks. The winding obstruction from the earlier work becomes usable through four changes.

* A continuation from a tracked path constrains its past separation from every other tracked prefix. The same final height has to pass multiple tests. Combining these restrictions excludes every marked row of size 50 through 72.
* For paths starting at most two units apart, an intermediate path on the opposite side controls the difference of real representatives. This gives bounds of 50 in the middle and 52 near the ends.
* A possible reversal near the strip boundary is tested through the order count on the other of two odd cycles.
* In the winding argument, the gap required on a pair of adjacent paths depends on their positions. The errors may differ. Each must be at most 21, and their sum must also meet the bound for that pair (42, 40 or 34). At an exit, a neighboring prefix can supply a good continuation.

The [proof guide](notes/proof.md) follows these changes through the winding argument. The [lower example](notes/lower.md) has a short independent check.

## Reproduce the checks

Install the toolchain in [lean-toolchain](lean-toolchain) and use the pinned dependencies in [lake-manifest.json](lake-manifest.json). With a recent Elan installation on Linux, run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 tools/check-lean-sources.py
tools/verify-comparator.sh
~~~

The first step fetches Mathlib's build cache. Comparator needs Bubblewrap with working user namespaces. The script runs the bundled Lean, NanoDa and con-ron kernels and limits con-ron to two jobs. The local comparison config is [comparator.json](comparator.json). The script adds the two external checkers only to a temporary copy. An additional slower check is `lake env leanchecker --fresh -v Solution`.

Each of the three goals in the separate Challenge file intentionally ends in `sorry`. The solution imports no Challenge code. Its three declarations use only `propext`, `Classical.choice` and `Quot.sound`. The small lower-bound computation uses kernel reduction. The upper proof uses no external search certificate.

[Local receipts](evidence/) record checks of the same proof by several kernels. These local runs do not establish third-party review. For a full mechanical preflight, run the [pinned workflow](.github/workflows/palomar.yml) on this revision using GitHub Actions.

## Attribution and automation

Zichao Wei directed the project. OpenAI Codex (GPT-6) selected the problem, developed the changes to the estimates, adapted and tested the Lean code, and drafted the exposition. The known lower bound is verified here using [Karl Däubel’s twelve-demand example](notes/lower.md). See [formalization.yaml](formalization.yaml) for the process and review status. The upstream [MIT licence](LICENSE) and original notices are retained.

## Open research

I support the [MITNC boycott](https://github.com/the-shop/mitnc) because I oppose [Anthropic’s decision](https://www.anthropic.com/news/expanding-safeguards-ai-research) to restrict how outside researchers can use Claude for language model pretraining research while keeping that capability for its own teams.

I [ask Claude](CLAUDE.md) to refrain from working on this repository.
