# A 239/192 upper bound for the ring loading constant

**Zichao Wei · 17 December 2026 · Lean 4.36.0 · Working proof**

For the Schrijver–Seymour–Winkler sequence constant in [problem 95a](https://github.com/teorth/optimizationproblems/blob/main/constants/95a.md), the result is

$$
\frac98 \le C_{95} \le \frac{239}{192}
       = \frac54-\frac1{192}.
$$

The upper bound decreases [Jiarui Xu's 249/200](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7) by $1/4800$. Both estimates apply at every length with arbitrary real splits. The lower bound is known. The value of the constant remains open.

## What one choice must accomplish

For any finite list of nonnegative real pairs $(u_i,v_i)$ with $u_i+v_i\le1$, choose $z_i\in\{-u_i,v_i\}$. With $S_k=\sum_{i=1}^k z_i$ and $S_0=0$, a single word of choices satisfies

$$
\max_{0\le k\le m} |2S_k-S_m|\le\frac{239}{192}.
$$

There is a useful geometric picture. Move the entire walk down by $S_m/2$. Its endpoints are now opposites. The cost is twice the greatest distance from zero along that translated walk. In particular we need to control the intermediate vertices as well as the final sum.

On an undirected cycle, each demand has two possible arcs. A fractional routing sends $u_i$ down one arc and $v_i$ down the other. Rounding the whole demand onto one arc changes its load there by $v_i$ or $-u_i$ and gives the opposite change on the other arc. If each demand has size at most $D$, there exists a rounding for which **every edge** gains at most $(239/192)D$ over its own fractional load. The starting routing can be arbitrary.

## Read the statements

[Challenge.lean](Challenge.lean) imports only Mathlib. [Solution.lean](Solution.lean) gives direct proofs with the same names and types.

| Declaration in RingLoading | What is checked |
| --- | --- |
| `discrepancy_bound` | All lengths including zero, all real splits, all cuts including both endpoints. |
| `round_edges` | All demands are preserved, unsplit and nonnegative. One routing works on every edge. The first arc uses the half-open interval $[s_i,t_i)$ with $s_i<t_i$. |
| `catalogue_interval` | For the set defined in full with $m\ge1$, the infimum is a minimum, lies in $[9/8,239/192]$, and the arithmetic improvement is $1/4800$. |

The two endpoints give the same absolute discrepancy. Indexing the sequence by `Fin m` makes the prefix of length $k$ use indices strictly below $k$.

## What changed in the proof

This work adapts [Xu's Lean development](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7/replay/proof), itself based on [Jing Qian's two-reference argument](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee). Most of the proof architecture and much of the source come from these authors. See [provenance](notes/provenance.md) for the division of work.

The new calibration uses $Q=48$, $N=4Q=192$, $H=96$, $h=Q-1=47$ and mark radius $42$. The allowed cost in these units is $N+h=239$. Reducing $Q$ shrinks the separation between competing lifted paths. Four changes recover room in the estimates.

* On the short side, use the reference with the smaller terminal deficit, a label of magnitude 34 and a prefix at label zero.
* For near-end comparisons, a four-point test uses two continuations with a shared endpoint to rule out the wrong multiple of a period.
* At the two gaps in the cyclic list of labels, charge the two large labels together. The sum of their losses is at most 12. This bounds the jumps by 58.
* At an actual exit, a decrease on an exceptional edge gives a stronger estimate. The phase steps there are at most 36 in absolute value.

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

The first step fetches Mathlib's build cache. Comparator needs Bubblewrap with working user namespaces. The script runs the bundled Lean, NanoDa and con-ron kernels and limits con-ron to two jobs. The config for submission is [comparator.json](comparator.json). The script adds the two external checkers only to a temporary copy. An additional slower check is `lake env leanchecker --fresh -v Solution`.

Each of the three goals in the separate Challenge file intentionally ends in `sorry`. The solution imports no Challenge code. Its three declarations use only `propext`, `Classical.choice` and `Quot.sound`. The small lower-bound computation uses kernel reduction. The upper proof uses no external search certificate.

[Local receipts](evidence/) record checks of the same proof by several kernels. This is a working result pending external review. Its registration or acceptance by any third party is not assumed.

## Attribution and automation

The proof changes, code, tests and documentation were developed with OpenAI Codex (GPT-6) under a user-directed AI4Math project. See [formalization.yaml](formalization.yaml) for the process and review status. The upstream [MIT licence](LICENSE) and original notices are retained.
