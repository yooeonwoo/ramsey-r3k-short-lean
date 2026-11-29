module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# A Short Proof that $R(3,k) = \Theta(k^2/\log k)$

This Challenge formalizes Theorems 1.2, 1.3 and 5.1, Corollary 5.2 and the headline estimate of
Samuel Harris, Zion Hefty, Paul Horn, Dylan King and Florian Pfender, *A short proof that
$R(3,k)=\Theta(k^2/\log k)$*, arXiv:2609.01782 [math.CO] (September 2026).

The Ramsey number $R(3,k)$ is the least $N$ such that every graph on $N$ vertices contains a
triangle or an independent set of size $k$. The independence number of a finite graph $G$ is
$\alpha(G)$, the largest size of a set of pairwise non-adjacent vertices. Shearer's function is
defined by $f(0) = 1$ and $f(d) = (1 + (d^2 - d) f(d-1)) / (d^2 + 1)$ for $d \ge 1$.
-/

namespace RamseyR3kShort

/-- The graph contains no clique on three vertices. -/
def IsTriangleFree {V : Type*} (G : SimpleGraph V) : Prop := G.CliqueFree 3

/-- Some independent vertex set has exactly `k` elements. -/
def HasIndepSetOfSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ G.IsIndepSet (S : Set V)

/-- The independence number $\alpha(G)$: the maximum cardinality of an independent set in a
finite graph. -/
noncomputable def indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | HasIndepSetOfSize G k}

/-- The Ramsey number $R(3,k)$: the least order forcing a triangle or an independent set of
size `k`. -/
noncomputable def ramsey3 (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ G : SimpleGraph (Fin N), ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k}

/-- Shearer's degree weight: $f(0) = 1$ and $f(d) = (1 + (d^2 - d) f(d-1)) / (d^2 + 1)$. -/
noncomputable def shearerF : ℕ → ℝ
  | 0 => 1
  | d + 1 => (1 + (((d : ℝ) + 1) ^ 2 - (d + 1)) * shearerF d) / (((d : ℝ) + 1) ^ 2 + 1)

/-- **Theorem 5.1 (Shearer 1991).** If $G$ is a finite triangle-free graph with degree sequence
$d_1, \dots, d_n$, then $\alpha(G) \ge \sum_{i=1}^n f(d_i)$. -/
theorem shearer_indep_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsTriangleFree G) :
    ∑ v : V, shearerF (G.degree v) ≤ (indepNum G : ℝ) := by sorry

/-- **Corollary 5.2 (Shearer's upper bound).** $R(3,k) \le (1 + o(1)) k^2/\log k$: for every
$k$ some order forces a triangle or an independent set of size $k$, and for every
$\varepsilon > 0$ and all large $k$, $R(3,k) \le (1 + \varepsilon) k^2 / \log k$. -/
theorem ramsey3_upper_bound :
    (∀ k : ℕ, Set.Nonempty {N : ℕ | ∀ G : SimpleGraph (Fin N),
      ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k}) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      (ramsey3 k : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / Real.log k := by sorry

/-- **Theorem 1.3.** For every $\varepsilon > 0$ and all large $n$ there is a triangle-free
graph $G$ on $n$ vertices with $\alpha(G) \le (10 + \varepsilon) \sqrt{n \log n}$. -/
theorem triangle_free_small_indep :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), IsTriangleFree G ∧
        (indepNum G : ℝ) ≤ (10 + ε) * Real.sqrt ((n : ℝ) * Real.log n) := by sorry

/-- **Theorem 1.2.** $R(3,k) \ge (1/200 + o(1)) k^2/\log k$: for every $\varepsilon > 0$ and
all large $k$, $R(3,k) \ge (1/200 - \varepsilon) k^2 / \log k$. -/
theorem ramsey3_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 200 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (ramsey3 k : ℝ) := by sorry

/-- **Headline theorem.** $R(3,k) = \Theta(k^2/\log k)$: there are positive constants
$c_1, c_2$ with $c_1 k^2/\log k \le R(3,k) \le c_2 k^2/\log k$ for all large $k$. -/
theorem ramsey3_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k : ℕ in Filter.atTop,
      c₁ * (k : ℝ) ^ 2 / Real.log k ≤ (ramsey3 k : ℝ) ∧
        (ramsey3 k : ℝ) ≤ c₂ * (k : ℝ) ^ 2 / Real.log k := by sorry

end RamseyR3kShort
