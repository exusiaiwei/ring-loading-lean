# The 12-demand lower example

The witness here is [Karl Däubel's example](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12#issuecomment-6147523981). [Maks23 had already attained the same bound](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12) with fourteen demands.

Work in units of $1/16$. The six rows

$$
(4,4),\ (5,11),\ (12,2),\ (8,8),\ (2,12),\ (11,5)
$$

are repeated twice. Their maximum size is 16. The sum of the first entries of the twelve rows is even and every pair total is even. Thus every allowed word has even total $S$. To beat 18 in these units, set $s=-S/2$. This gives an integer walk starting at $s$, ending at $-s$, adding $-u_i$ or $v_i$ at each step and always staying in $[-8,8]$.

Write $T(s)$ for the set of endpoints reachable from $s$ through a single block. Start with $\{s\}$. For each pair $(u,v)$ replace the current set $E$ by

$$
\big((E-u)\cup(E+v)\big)\cap[-8,8].
$$

The result for each nonnegative start is below. For negative starts, the computed relation has $T(-s)=-T(s)$. This symmetry can also be checked by running the same six updates.

| $s$ | $T(s)$ | $\bigcup_{t\in T(s)} T(t)$ |
| ---: | --- | --- |
| 0 | −6, 6 | −6, 6 |
| 1 | −5, −3, 5, 7 | −7, −5, 1, 3, 7 |
| 2 | −4, −2, 6 | −8, −6, 0, 2, 4, 8 |
| 3 | −3, −1, 7 | −7, −5, 1, 3, 5 |
| 4 | −8, 0, 8 | −6, 6 |
| 5 | −7 | 5, 7 |
| 6 | −6 | 6 |
| 7 | −7, −5 | 5, 7 |
| 8 | −6 | 6 |

The last column always omits $-s$. Hence the cost is at least $18/16=9/8$. The steps $(-4,-5,2,-8,-2,5,4,-5,2,8,-2,-11)$ attain 18 before division by 16. [A short Python check](../tools/check-lower.py) reproduces the table and independently evaluates all 4,096 words.

[Interval.lean](../C95/Interval.lean) checks the lower inequality by a slightly different calculation. It works with the doubled height $p=2s$, allows all 35 integer starts between −17 and 17, and uses kernel reduction to show that none reaches $-p$ while staying strictly inside the interval of radius 18. The theorem `reaches` proves that every successful word would appear among the computed endpoints. No trusted external table is needed.
