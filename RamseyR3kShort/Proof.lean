module

public import RamseyR3kShort.Asymptotics
public import RamseyR3kShort.UnionBound

@[expose] public section

/-!
# Main results

The lower bound of the paper follows from the random construction: Theorem 1.3 is
`Construction.small_indep_proved`, and inverting it gives Theorem 1.2. Together with
Shearer's upper bound this yields the order of magnitude of `R(3,k)`.
-/

namespace RamseyR3kShort

open Filter

/-- Theorem 1.3. Large vertex sets support triangle-free graphs with small independence
number. -/
theorem small_indep_proved :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsTriangleFree G ∧
        (indepNum G : ℝ) ≤ (10 + ε) * Real.sqrt ((n : ℝ) * Real.log n) :=
  Construction.small_indep_proved

/-- Theorem 1.2. The Ramsey number has asymptotic lower coefficient at least `1/200`. -/
theorem lower_proved :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (1 / 200 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (ramsey3 k : ℝ) :=
  lower_of_construction small_indep_proved

/-- The Ramsey number `R(3,k)` grows like `k² / log k`. -/
theorem theta_proved :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k : ℕ in atTop,
      c₁ * (k : ℝ) ^ 2 / Real.log k ≤ (ramsey3 k : ℝ) ∧
        (ramsey3 k : ℝ) ≤ c₂ * (k : ℝ) ^ 2 / Real.log k :=
  theta_of_lower lower_proved

end RamseyR3kShort
