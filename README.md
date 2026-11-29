# A short proof that R(3,k) = Θ(k²/log k)

This Lean 4 formalization proves the main results of Samuel Harris, Zion Hefty, Paul Horn, Dylan King and Florian Pfender's *A short proof that $R(3,k)=\Theta(k^2/\log k)$*. The Ramsey number $R(3,k)$ is the least $N$ such that every graph on $N$ vertices contains a triangle or an independent set of size $k$. [Paper on arXiv](https://arxiv.org/abs/2609.01782)

| Declaration in `RamseyR3kShort` | Mathematical statement |
| --- | --- |
| `shearer_indep_bound` | Theorem 5.1 (Shearer 1991). A finite triangle-free graph with degrees $d_1,\dots,d_n$ has $\alpha(G)\ge\sum_i f(d_i)$, where $f(0)=1$ and $f(d)=(1+(d^2-d)f(d-1))/(d^2+1)$. |
| `ramsey3_upper_bound` | Corollary 5.2. For every $k$ some order forces a triangle or an independent set of size $k$. For every $\varepsilon>0$ and all large $k$, $R(3,k)\le(1+\varepsilon)k^2/\log k$. |
| `triangle_free_small_indep` | Theorem 1.3. For every $\varepsilon>0$ and all large $n$ there is a triangle-free graph on $n$ vertices with $\alpha(G)\le(10+\varepsilon)\sqrt{n\log n}$. |
| `ramsey3_lower_bound` | Theorem 1.2. For every $\varepsilon>0$ and all large $k$, $R(3,k)\ge(1/200-\varepsilon)k^2/\log k$. |
| `ramsey3_theta` | $R(3,k)=\Theta(k^2/\log k)$: there are $c_1,c_2>0$ with $c_1k^2/\log k\le R(3,k)\le c_2k^2/\log k$ for all large $k$. |

## Proof

**Upper bound (Section 5).** `Weights.lean` proves that $f$ is positive and decreasing with decreasing drops. `ShearerLocal.lean` and `Shearer.lean` carry out the averaging argument: removing a suitable vertex with its neighbourhood lowers the total weight by at most one. `Upper.lean` proves $k f(k)\ge\log k-5$ and deduces that $\lfloor k/f(k)\rfloor$ vertices force a triangle or an independent set of size $k$.

**Finite probability.** The random construction lives on a finite sample space, so a law is a table of nonnegative weights with sum one. `Concentration.lean` has events, expectations, independent pairs, products and a Chernoff bound $\Pr(\sum X_i\ge a)\le\exp(((e-1)\mu-a)/b)$ for independent coordinates in $[0,b]$. `Independence.lean` proves that functions of disjoint blocks of coordinates are independent, by gluing two samples along a set of coordinates, and extends the Chernoff bound to such blocks. `Exposure.lean` contains the ordered exposure lemma: if the eligibility of each bit is decided by earlier bits, then all eligible bits are absent and at least $q$ bits are eligible with probability at most $(1-p)^q$.

**Construction (Section 2).** `Construction.lean` defines the two-coloured blow-up with the deletion rules and proves that the result is triangle-free. `RandomGraph.lean` sets up the sample space: two colours, each a family of independent edge bits on `Fin m` and a uniform map `Fin n → Fin m`.

**Deleted edges (Section 3).** `Deletions.lean` is the deterministic core of Lemma 3.2: closed pairs are fibre pairs or cherries, and cherries are counted in three classes according to how many vertices lie over a neighbourhood. `GoodEvent.lean` defines the good event of one colour and bounds the closed pairs on it. `GoodProb.lean` bounds the probability that it fails (Lemma 3.1 and the union bounds of Lemma 3.2).

**Independent sets (Section 4).** `Projection.lean` proves Lemma 4.1. `Survival.lean` applies the exposure lemma to a set $J$ on which one projection is injective: a base pair spanned by $J$ is eligible when the corresponding pair of vertices is not closed, and an eligible present bit would be a surviving edge.

**Parameters.** With $L=\log n$ and $w=\sqrt{nL}$, the base graphs have $\lfloor n/L^2\rfloor+1$ vertices and density $\sqrt{L/n}$, sets of size $\lfloor 10w\rfloor+1$ are excluded, and the sets $J$ have size $\lfloor 4w\rfloor+1$. `Parameters.lean` and `Numerics.lean` show that for $L\ge 2000$ and $L^{64}\le n$ every failure probability is at most $e^{-L}$, and `UnionBound.lean` adds them up. `Asymptotics.lean` inverts Theorem 1.3 into Theorem 1.2 and combines the two bounds.

## Differences from the paper

The statements are those of the paper, with each $o(1)$ written as "for every $\varepsilon>0$, eventually" and with explicit integer roundings. The proof of Theorem 1.3 follows the same construction and the same lemmas, with these changes.

- The final union bound runs over the sets $J$ of size about $4\sqrt{n\log n}$ on which a projection is injective, obtained from Lemma 4.1 with the fraction $2/5$, instead of over the sets of size $10\sqrt{n\log n}$. This leaves more room, so weaker constants suffice in Lemma 3.1.
- Closed pairs are counted as distinct pairs. A pair inside a fibre lies in the neighbourhood of every neighbour of that fibre, so the sum over all base vertices in Lemma 3.2 would count it many times; fibre pairs are counted once and only the remaining pairs with multiplicity.
- The small class of Lemma 3.2 uses the Chernoff bound for bounded variables on disjoint blocks of edges in place of McDiarmid's inequality.
- Lemma 4.2 is proved as a bound on the joint probability with the good event. The ordered exposure uses a martingale and no conditioning on later edges.

## Local verification

The project targets Lean and Mathlib `v4.35.0-rc2`. `Challenge.lean` supplies the comparator statements. `Solution.lean` imports the independent proofs through `RamseyR3kShort.lean`.

```sh
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
```

`Challenge.lean` contains the five definitions and the five theorem statements (with deliberate `sorry` placeholders). `comparator.json` selects the five theorem names (with `"definition_names": []`) and permits only the standard kernel axioms `propext`, `Classical.choice` and `Quot.sound`.

## References

- S. Harris, Z. Hefty, P. Horn, D. King and F. Pfender, *A short proof that $R(3,k)=\Theta(k^2/\log k)$*, arXiv:2609.01782, 2026.
- J. B. Shearer, *A note on the independence number of triangle-free graphs, II*, J. Combin. Theory Ser. B **53** (1991), 300–307, https://doi.org/10.1016/0095-8956(91)90080-4.
- J. H. Kim, *The Ramsey number $R(3,t)$ has order of magnitude $t^2/\log t$*, Random Structures Algorithms **7** (1995), 173–207, https://doi.org/10.1002/rsa.3240070302.

## License

Apache-2.0. Maintainer: Eonwoo Yoo (yooeonwoo).
