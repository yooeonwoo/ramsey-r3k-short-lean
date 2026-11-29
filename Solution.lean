module

public import RamseyR3kShort

@[expose] public section

/-!
# Off-diagonal Ramsey numbers: proved statements

The five compared statements of `Challenge.lean`, each derived from the development in
`RamseyR3kShort`.
-/

namespace RamseyR3kShort

/-- Theorem 5.1. A triangle-free graph has independence number at least its total weight. -/
theorem shearer_indep_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsTriangleFree G) :
    ∑ v : V, shearerF (G.degree v) ≤ (indepNum G : ℝ) :=
  shearer_bound_proved G hG

/-- Corollary 5.2. The forcing order exists for every size and satisfies Shearer's upper bound. -/
theorem ramsey3_upper_bound :
    (∀ k : ℕ, Set.Nonempty {N : ℕ | ∀ G : SimpleGraph (Fin N),
      ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k}) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      (ramsey3 k : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / Real.log k :=
  upper_proved

/-- Theorem 1.3. Large vertex sets support triangle-free graphs with small independence number. -/
theorem triangle_free_small_indep :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), IsTriangleFree G ∧
        (indepNum G : ℝ) ≤ (10 + ε) * Real.sqrt ((n : ℝ) * Real.log n) :=
  small_indep_proved

/-- Theorem 1.2. The Ramsey number has asymptotic lower coefficient at least 1/200. -/
theorem ramsey3_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 200 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (ramsey3 k : ℝ) :=
  lower_proved

/-- The Ramsey number grows on the order of the square divided by the logarithm. -/
theorem ramsey3_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k : ℕ in Filter.atTop,
      c₁ * (k : ℝ) ^ 2 / Real.log k ≤ (ramsey3 k : ℝ) ∧
        (ramsey3 k : ℝ) ≤ c₂ * (k : ℝ) ^ 2 / Real.log k :=
  theta_proved

end RamseyR3kShort
