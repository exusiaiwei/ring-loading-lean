# How the proof gets to 239/192

This guide focuses on the estimates that change at $Q=48$. The complete proof is in [C95](../C95). For the underlying winding construction, see [Jiarui Xu's working paper at $Q=50$](https://github.com/kryptonite309/ring-loading-249-200/blob/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper/paper.pdf) and [Jing Qian's earlier construction](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee). All numbers below refer to the present formalization.

## 1. Why a walk on a strip appears

Choose a step $-u_i$ or $v_i$ at each row. Let $S_j$ be the sum through row $j$. For any starting height $x$, the walk ends at $x+S_m$. Requiring the endpoint to be $-x$ determines $x=-S_m/2$. Consequently the cost of the word is twice the largest absolute height on this centered walk.

Remove zero rows and normalize the largest size $d_i=u_i+v_i$ to $N$. A counterexample at the new coefficient would have no centered walk of cost at most $N+h$. The following are the constants used throughout.

| Quantity | Value |
| --- | ---: |
| Quarter width $Q$, half width $H$, full width $N$ | 48, 96, 192 |
| Excess $h=Q-1$ | 47 |
| Cost budget $N+h$ | 239 |
| Mark radius $T$ | 42 |
| Spacing parameter $q=Q-4$ | 44 |
| Number of edges on each odd cycle | 45 |
| Main cyclic grid size and half-length | 46, 23 |
| Forward margin $h_*$ | 27 |

The basic strip for the auxiliary walks is $[-H,H]$. Suppose an initial path and a final path in it have opposite exterior endpoints and a gap $g$ where we would like to join them. Translating each by half the gap in opposite directions gives a centered walk of cost at most $N+|g|$. Hence the counterexample assumption forces $|g|>h$. This simple gap principle is the starting point for the stronger tests below.

See [Defs](../C95/Defs.lean), especially `centered_iff`, `normalized_or_cheap` and `reduce_to_normalized`.

## 2. Two references and one common rule

The adjacent-cut argument selects a last row with steps $-w\pm R$ and $|R-Q|<1$. Set

$$
f=49-R,\qquad r=R-47,\qquad f+r=2.
$$

There are two strip paths on the preceding rows, called the body. They start within $f$ of $w$ and end near the two strip boundaries. Write $A_+$ for the distance of the lower endpoint to $-H$ and $A_-$ for that of the upper endpoint to $H$. This indexing agrees with the sign of the label tested against each reference. The crucial strict inequality is

$$
A_++A_-<2f<4.
$$

Track paths starting at $w+t$ for **every real label** with $2\le |t|\le46$. On each row a common nonincreasing choice rule is used. If a higher input goes up, a lower input also goes up. This couples what two prefixes can do on that row.

For a continuation ending at $y$, comparison against a prefix labelled $s$ involves the function

$$
\Phi(s+y)=\min\{|s+y|-r,\ 96-f-|s+y|\}.
$$

Indeed the two choices of the last row put the smaller absolute endpoint error at $\big||s+y|-R\big|$. The remaining translation allowance is $47$ minus that error. If a permitted splice had gap no larger than this allowance, it would give a word at the target cost. This is the reason for the strict gap inequalities in the Lean code. In paired comparisons it matters that the same tracked continuation has the same $y$ in both tests.

The main tracking cap is $44-2r$. A separate cap of 46 is used for short rows. See [Sec1_TwoRefs](../C95/Sec1_TwoRefs.lean) and [Sec2_Splices](../C95/Sec2_Splices.lean) for `total_deficit`, `phi_eq_min`, `endpoint_alternative`, `Controlled` and `build_common_history`.

## 3. Excluding the short interval

A marked row has $|d-96|\le42$. We first exclude $54\le d\le76$. Choose a sign $e$ for which $A_e\le2$. Consider the input heights $L,S,T,A,B$ of the labels $46e,2e,-46e,-2e,-34e$, respectively, and one prefix at label zero, with height $z$. The short-side separation argument permits reflection so that $L,S<0<T,A,B$.

For a directed comparison $(p,q)$ of price $m$, the three inequalities used here are

* $|p-q|>m$,
* $|p+d-q|>m$ when the up move from $p$ is legal,
* $|p-d-q|>m$ when the down move from $p$ is legal.

The second or third comparison uses the opposite step on the other prefix and the continuation from the first. The proof checks the bridge and recovery conditions explicitly. The short-row tests give the following prices.

| Pair | $L,A$ | $S,T$ | $L,S$ | $T,A$ | $B,A$ | $L,B$ | $L,z$ | $B,z$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $m$ | 44 | 44 | 40 | 38 | 28 | 14 | 42 | 30 |

Here is the arithmetic behind `short_obstruction`. If $p\le q$, up is legal at $p$ and $d\le2m$, then the first two comparisons force $q>p+d+m$. There is an analogous statement for down. Applying this first to $L,A$ and $S,T$ gives $A>L+d+44$ and $T>S+d+44$. Comparing $L,S$ gives $S+40<L<u-96$. In particular $L>-56$. The comparisons of $T,A$ force $T+d+38<A$. It follows that $d<55$.

Now $B+28<A$ and $B+d+28<A$, while $B>L+d+14$. If $z<L$, its distance from $L$ forces $L>-54$, which contradicts the preceding bounds on $B$. The remaining order forces $z>L+d+42$ and then $z>B+d+30$, also impossible. The intermediate magnitude 34 and the zero prefix supply exactly the extra tests at the lower end of the range.

See [Sec3_4_Lift](../C95/Sec3_4_Lift.lean), `short_tests`, `short_walk`, `short_both` and `no_short_marked_row`.

## 4. Lifting a comparison without losing a period

Set $\tau=d-H$, $k=|\tau|$, $W=H+k$. At a marked row, a projection sends the input heights into an interval of width $W$. Two real lifts $F(s),G(s)$ describe labels $s$ and $s-Q$ on opposite halves, with a half-period shift. A modular estimate on their difference permits an unknown multiple of $W$. The choice of that multiple matters for the winding count.

For the tilted comparison the target estimate is

$$
|F(s)-G(t)| \le |s-t-1| + k/2+3
$$

on the ranges specified in `pivot_tilted`. The central comparisons are obtained using nearby anchors. One endpoint argument for $2\le s\le3$ links $F(s)$ to $G(11)$ through $G(23)$ and $F(21)$. The underlying four labels are $(s,-25,21,-37)$. Three links have real estimates. For the last link take the short modular representative. If the four signed differences do not add to zero, their sum has magnitude at least $W$.

The four size bounds put the sum of absolute values below $2W-136$. A wrong representative thus requires $136<W\le138$ and $W=d$. Reverse the direction if necessary. Subtract the oriented differences from $W/2$. The resulting four positive arc lengths have sum at most $W$. For the three consecutive arcs with known input congruences, actual differences are either the arc itself or the arc minus $W$. Two consecutive negative translates would exceed the available strip width. The common rule now permits two adjacent arcs to be tested with one tracked terminal value, at label 21 or label −37. The combined price bounds used by `F_L` are 80 and 73, respectively. In either case the strict comparison contradicts the available sum of the two arcs. Reflection supplies the other end.

The same idea controls short substeps. A step of length at most two with lifted change greater than 54 would leave less than 84 for two consecutive arcs. At least one of the two outer endpoints supplies the stronger continuation estimate, forcing a sum of at least 84. The resulting bounds on both halves apply also between grid labels.

Key lemmas in [Sec3_4_Lift](../C95/Sec3_4_Lift.lean) include `arc_chain`, `pay_sum`, `quartet`, `F_L`, `G_R`, `nearby`, `two_arcs` and `end_steps`. See [TurnLift](../C95/TurnLift.lean) for `phase_smooth`.

## 5. Coupling the two jumps

The grid goes from −46 to −2 and from 2 to 46, with step two on each half. The jumps through zero and across the period require separate estimates. For a large label $t=\pm46$ put

$$
b_t=6-f+A_{\operatorname{sign}(t)}.
$$

Against $s=\pm2$ the continuation from $t$ has price at least $|t-s|-b_t$. This follows by considering the central and outer terminal alternatives in $\Phi$. The joint bound in section 2 implies $b_{46}+b_{-46}<12$. Thus an unusually large loss on one side leaves less than six on the other.

Here is how that saves room. The preliminary bound $k+20$ suffices for $k\le38$. Otherwise $134<W=d\le138$. Orient the two full increments $X,Y$ so that $X\ge36$ and $Y\ge-6$. For a putative oriented jump $J>58$ the complementary arcs $Z,U$ obey

$$
X+Z=Y+U=W-J<80,\qquad Z,U\ge40.
$$

In particular $Z<44$. A small-label test of price 44 forces the corresponding input difference to be $Z-W$ and fixes the move at that endpoint. Two successive translates by $-W$ cannot fit in the strip since $2W-(X+Z)>192$. Consequently $X$ must pay the large-label price $44-b_{46}$, after relabelling signs if necessary.

If $Z$ is charged to the other large label, the two strict prices sum to at least $44+48-12=80$, a contradiction. If both are charged to the same large label, its loss must exceed six, so the other loss is below six. The fixed move and the common rule then force $Y$ and $U$ to pay prices exceeding 38 and 42, again a contradiction. Hence the jump is at most 58. The opposite direction is handled by the orientation bounds.

The precise sign cases are in [TurnShortEdges](../C95/TurnShortEdges.lean), `age_large`, `guard_arc`, `Scene.jump` and `jump_large`. [TurnSpan](../C95/TurnSpan.lean) combines the bounds in `jump_zero` and `jump_wrap`.

## 6. The exit and the contradiction

The initial and terminal marks have opposite signs. Choose a positive mark followed by a negative mark, with only unmarked rows between them. The odd-cycle comparison transports order counts through this block. As in Xu's argument, an additional large label one unit inward and the joint deficit estimate rule out a long exit. At a row exit we have $\tau\le17+f/2<18$ and $k\le20$. See [Sec5_OddCycles](../C95/Sec5_OddCycles.lean), `exit_tuned` and `exit_is_final_or_close`.

An actual exit gives a better bound of 36 for the absolute phase steps. For $k\le16$ the jump estimate $k+20$ is enough. On a shorter row the two endpoint pairs have error at most $k/2+4$ in place of $k/2+8$. For $\tau>16$ the exceptional decrease yields a gap strictly between $W+38$ and 156. The corresponding full lift increment is congruent to the negative of that gap and at most six. It must therefore be at most $-38$. Combining this with the paired bounds gives the required jump bound since $k\le18$ here. See [TurnExitSteps](../C95/TurnExitSteps.lean), `short_limits`, `long_limit` and `exit_steps`.

For the last stage, the entrance lift advances by one period in 46 edges. The entrance ordering bounds give a run of 23 consecutive edges on the same sheet. Across that half-period, compare the outgoing height $z$ with two tests $\ell,\ell-d$ and use the lifted representative $L$ to correct the order count by $(\ell-L)/W$. The common tests transport the corrected count across the run. The exit lift drops by at least 40 over the run, while the two endpoint heights differ by more than 42. The strict endpoint margins contradict the transported count. When the block ends at the final vertex instead, the terminal order count over a period gives the contradiction.

The relevant steps are `clean_real`, `transport`, `half_lower`, `exclude_row_given_tests`, `common_pair`, `exclude_row` and `exclude_final` in [TurnMoving](../C95/TurnMoving.lean), [TurnAlgebra](../C95/TurnAlgebra.lean), [TurnRow](../C95/TurnRow.lean) and [TurnTerminal](../C95/TurnTerminal.lean). [TurnFinal](../C95/TurnFinal.lean) rules out the two-reference configuration. [Main](../C95/Main.lean) discharges the original contradiction and applies the [uncrossing reduction](../C95/Routing.lean). The [infimum proof](../C95/Interval.lean) and [known lower example](lower.md) are separate from the upper-bound argument.
