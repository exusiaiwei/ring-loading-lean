# How the proof gets to 229/184

This guide focuses on the estimates that change at $Q=46$. The complete proof is in [C95](../C95). For the underlying winding construction, see [Jiarui Xu's working paper at $Q=50$](https://github.com/kryptonite309/ring-loading-249-200/blob/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper/paper.pdf) and [Jing Qian's earlier construction](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee). All numbers below refer to the present formalization.

## 1. Why a walk on a strip appears

Choose a step $-u_i$ or $v_i$ at each row. Let $S_j$ be the sum through row $j$. For any starting height $x$, the walk ends at $x+S_m$. Requiring the endpoint to be $-x$ determines $x=-S_m/2$. Consequently the cost of the word is twice the largest absolute height on this centered walk.

Remove rows with a zero part and normalize the largest size $d_i=u_i+v_i$ to $N$. A counterexample at the new coefficient would have no centered walk of cost at most $N+h$. The following are the constants used throughout.

| Quantity | Value |
| --- | ---: |
| Quarter width $Q$, half width $H$, full width $N$ | 46, 92, 184 |
| Excess $h=Q-1$ | 45 |
| Cost budget $N+h$ | 229 |
| Mark radius $T$ | 42 |
| Spacing parameter $q=Q-4$ | 42 |
| Number of edges on each odd cycle | 43 |
| Main cyclic grid size and half-length | 44, 22 |
| Forward margin $h_*$ | 25 |

The basic strip for the auxiliary walks is $[-H,H]$. Suppose an initial path and a final path in it have opposite exterior endpoints and a gap $g$ where we would like to join them. Translating each by half the gap in opposite directions gives a centered walk of cost at most $N+|g|$. Hence the counterexample assumption forces $|g|>h$. This simple gap principle is the starting point for the stronger tests below.

See [Defs](../C95/Defs.lean), especially `centered_iff`, `normalized_or_cheap` and `reduce_to_normalized`.

## 2. Two references and one common rule

The adjacent-cut argument selects a last row with steps $-w\pm R$ and $|R-Q|<1$. Set

$$
f=47-R,\qquad r=R-45,\qquad f+r=2.
$$

There are two strip paths on the preceding rows, called the body. They start within $f$ of $w$ and end near the two strip boundaries. Write $A_+$ for the distance of the lower endpoint to $-H$ and $A_-$ for that of the upper endpoint to $H$. This indexing agrees with the sign of the label tested against each reference. The crucial strict inequality is

$$
A_++A_-<2f<4.
$$

Track paths starting at $w+t$ for **every real label** with $2\le |t|\le44$. On each row a common nonincreasing choice rule is used. If a higher input goes up, a lower input also goes up. This couples what two prefixes can do on that row.

For a continuation ending at $y$, comparison against a prefix labelled $s$ involves the function

$$
\Phi(s+y)=\min\{|s+y|-r,\ 92-f-|s+y|\}.
$$

Indeed the two choices of the last row put the smaller absolute endpoint error at $\big||s+y|-R\big|$. The remaining translation allowance is $45$ minus that error. If a permitted splice had gap no larger than this allowance, it would give a word at the target cost. This is the reason for the strict gap inequalities in the Lean code. In paired comparisons it matters that the same tracked continuation has the same $y$ in both tests.

The main tracking cap is $42-2r$. A separate cap of 44 is used for short rows. See [Sec1_TwoRefs](../C95/Sec1_TwoRefs.lean) and [Sec2_Splices](../C95/Sec2_Splices.lean) for `total_deficit`, `phi_eq_min`, `endpoint_alternative`, `Controlled` and `build_common_history`.

## 3. Testing a continuation against the past

Write $z_i(a)$ for the height with label $a$ after $i$ rows under a common rule. Suppose a legal continuation from $z_i(a)$ ends at $y$. It can be a new continuation. It need only share the prefix through $i$ with the original history. Comparing the prefix of label $b$ with this path at every earlier vertex gives

$$
\Phi(b+y)<|z_j(a)-z_j(b)|<184-\Phi(b+y)\quad(0\le j\le i).
$$

For the second inequality, start with the actual label distance at $j=0$. If the steps coincide, the distance stays unchanged. Otherwise the common rule makes the higher path go down and the lower one go up. Starting from a gap $g$, the new gap is $|d-g|$ for row size $d\le184$. The strict lower bound on $g$ thus gives the upper bound after this step. This argument can be applied retrospectively, even to a continuation which immediately leaves the common rule.

Here is a concrete use. Let $50\le d\le72$, let $p$ be a tracked height before this row, and try either legal step from it. Let $q$ and $z$ be two comparison heights. We can compare against the continuation at two vertices. If its endpoint forces a sum of prices at least $P$, we get

$$
P < |p-q\pm d| + \min\{|p-z|,184-|p-z|\}.
$$

The first comparison uses the opposite step of the row in a splice. The second uses a tracked prefix at the present vertex. The proof supplies the assumptions needed for each comparison. In particular, the second comparison needs the common history.

Choose a sign $e$ so that the terminal deficit for $44e$ is at most 2. Use the labels $44e,2e,-44e,-2e,-34e$, along with an additional prefix at label zero. For example, with $p$ on $44e$ and the appropriate accuracy bound 2, the labels $-34e,-2e$ give $P=56$. Across all the comparisons, these constraints contradict both possible orders of the tracked heights. No row in the displayed size range can occur in the body of this normalized counterexample.

See `short_retro`, `TwinPrices`, `short_twin` and `no_short_marked_row` in [Sec3_4_Lift](../C95/Sec3_4_Lift.lean).

## 4. Real representatives and the two grids

At a marked row let $\tau=d-92$, $k=|\tau|$ and $W=92+k$. Here $k\le42$. The projected positions have period $W$. Two lifts $F(s),G(s)$ compare the labels $s$ and $s-46$ with a shift of half a period. Upper bounds on distances modulo $W$ allow a choice of translate. Retaining a consistent real representative is essential when counting turns. The anchors use 24 and 22. A four-edge comparison bounds the possible change of sheet near an endpoint.

The following estimate applies to real labels, including the points between grid positions. Take $a,c$ of the same sign with $2\le x=|a|\le y=|c|\le44$ and $y-x\le2$. Introduce a label $b$ of the opposite sign. Its magnitude can be taken from this list, in order.

| Condition | $\lvert b\rvert$ |
| --- | ---: |
| $x\le4$ | $46-y$ |
| $40\le x\le y\le42$ | $6$ |
| $42\le x$ | $4$ |
| Otherwise | $46-x$ |

Suppose the step $J$ between the chosen lifts is too large. Two short complementary arcs through $b$ then have lengths $X,Y$ with $X+Y=W-J$. The actual up/down choice on the middle path determines which arc can be tested using that path. The common rule allows the other arc to be tested from the appropriate outer path. The amount required is bounded in both directions. Near $x=2$, when both continuations finish near the boundary, one uses their joint terminal separation. In the mixed case the errors obey $f+r=2$. Away from this end the two label distances lie in $[46,48]$ and a signed comparison improves the price of an arc.

The sum of the two prices is at least 82 throughout, and at least 84 when $6\le x\le y\le42$. Since $W\le134$, this bounds the ordinary step by 52 and by 50 respectively. These are inequalities on the lifts themselves.

There are two indexing conventions.

* Each of the two orientation cycles has 43 edges. Near a possible reversal of a short projected difference, a continuation test against the other reference constrains the overlap. Applying the order count on the better oriented cycle first rules out the ambiguity on the other cycle.
* The winding argument uses 44 labels modulo 92. In integer coordinates the extended list is $g(i)=2i-44+2\lfloor i/22\rfloor$. It obeys $g(i+22)=g(i)+46$. Ordinary steps have size two, and the two remaining gaps have size four. At these gaps the phase step is at most 58.

See [Sec3_4_Lift](../C95/Sec3_4_Lift.lean) for `quartet`, `two_arcs`, `choose_pivot`, `pivot_sum`, `end_substep_F`, `end_substep_G` and `near_reversal`. See [Sec5_OddCycles](../C95/Sec5_OddCycles.lean) for orientation counts, and [TurnGrid](../C95/TurnGrid.lean), [TurnShortEdges](../C95/TurnShortEdges.lean) and [TurnSpan](../C95/TurnSpan.lean) for the winding grid.

## 5. Dividing the two error allowances

Choose a positive mark followed by a negative mark with unmarked rows between them. The odd-cycle comparison forces $\tau\le17+f/2<18$ if the exit is a row. The short-row exclusion gives $k\le20$ there. Using the exceptional decrease improves the actual exit phase steps to at most 36.

The winding argument transports a comparison across two neighboring paths. In the case of a shared test walk, [`FoldPair`](../C95/TurnInputs.lean#L47-L54) imposes two kinds of bounds on the errors $P,P'$.

1. **Each error is at most 21.** At every vertex of the block, [`TurnGap`](../C95/TurnGap.lean#L33-L35) gives strict separations greater than $46-P$ and $46-P'$ from the test walk. Both separations therefore exceed 25. This lets [`turn_order_pair`](../C95/TurnSuffix.lean#L47-L56) transport the order count for each path.
2. **The sum satisfies $P+P'\le 92-J$.** Here $J$ bounds the phase step on this edge. At the entrance, if the test walk lay between the two paths, their distance would exceed $(46-P)+(46-P')\ge J$. The phase step bound rules this out on the same sheet. This is the additional comparison in [`turn_nojump_pair`](../C95/TurnSuffix.lean#L58-L82).

The individual caps apply in all three rows.

| Pair | $J$ | Largest allowed sum |
| --- | ---: | ---: |
| Ordinary, with both magnitudes in $[6,42]$ | 50 | 42 |
| Other ordinary pairs | 52 | 40 |
| Gaps of length four | 58 | 34 |

This distinction matters at the cut joining $44$ to $-44$. Away from the case where the test is close enough to an actual input, folding a continuation against the appropriate reference allows 18 in general. By [fold_cut_trial](../C95/TurnFoldExit.lean), we can take 16 for a deficit at most 2. Since $A_++A_-<4$, at least one side meets that test. The two costs can therefore be bounded by 16 and 18 in some order. Both are at most 21 and their sum is 34. By contrast, 22 and 12 would meet the sum bound but give only a strict lower bound of 24 for the first separation, which does not guarantee a separation above 25.

This distinction between the individual and joint bounds clarifies a point raised in the Palomar review of [the submitted version](https://github.com/exusiaiwei/ring-loading-lean/tree/d9ee47ec60e3b099c8bc447f4b669815b911259a). Both conditions were already explicit in the Lean proof.

For ordinary pairs the division argument uses the magnitude of the antipodal label and tests at the two boundaries. Near the small and large ends, a test using the other large input supplies the missing comparison.

A small change of lifted value can hide a change of period in the true representatives. In the case needing an extra test, the prefixes at neighboring labels have heights $p,q$ at one vertex, with $56\le |p-q|\le86$. This gives an accurate continuation from $p$. Fold against the reference for label $s$ using the allowance $|s|+A(s)-4$. Either one finds the required continuation directly or the distance to the reference is very large. In that case $q$ is substantially closer. Translation to $q$ forces a suffix whose endpoint violates the splice test for the neighboring label. This argument also treats the wrap from $44$ to $-44$.

The entrance advances by a period. The order comparisons give a run of 22 edges on the same sheet. Across it one transports an order count corrected by the period of the chosen representative. At a row exit the phase drops by at least 38 over the run and the two tracked endpoint heights differ by more than 40. The two endpoint inequalities for the corrected count are incompatible. At a terminal exit the contradiction follows from transport over a full period. Thus no counterexample gives the required two references.

See [TurnTranslate](../C95/TurnTranslate.lean), [TurnExitSteps](../C95/TurnExitSteps.lean), [TurnGap](../C95/TurnGap.lean), [TurnInputs](../C95/TurnInputs.lean), [TurnSuffix](../C95/TurnSuffix.lean), [TurnMoving](../C95/TurnMoving.lean), [TurnRow](../C95/TurnRow.lean), [TurnTerminal](../C95/TurnTerminal.lean) and [TurnFinal](../C95/TurnFinal.lean). [Main](../C95/Main.lean) obtains the arbitrary-length theorem and uses [Routing](../C95/Routing.lean) for the cycle reduction. [Interval](../C95/Interval.lean) proves attainment and checks the [lower example](lower.md).
