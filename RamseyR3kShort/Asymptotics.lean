module

public import RamseyR3kShort.Upper
import Mathlib.Tactic

@[expose] public section

/-!
# From independence numbers to Ramsey numbers

Inverting the bound of Theorem 1.3 at `n ≈ (1/200 - ε) k² / log k` gives the lower bound of
Theorem 1.2, and combining it with Corollary 5.2 gives the order of magnitude of `R(3,k)`.
-/

namespace RamseyR3kShort

open Filter

/-- Inverting the all-orders small-independence estimate gives the coefficient 1/200. -/
theorem lower_of_construction
    (construct : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsTriangleFree G ∧
        (indepNum G : ℝ) ≤ (10 + ε) * Real.sqrt ((n : ℝ) * Real.log n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (1 / 200 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (ramsey3 k : ℝ) := by
  intro ε hε
  let c : ℝ := 1 / 200 - ε
  by_cases hc : 0 < c
  · let f (k : ℕ) := c * (k : ℝ)^2 / Real.log k
    let n (k : ℕ) := ⌊f k⌋₊
    have ht : Tendsto f atTop atTop := by
      apply tendsto_atTop_mono' _ (f₁ := fun k : ℕ => c * (k : ℝ)) _
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hl : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
      apply (le_div_iff₀ hl).mpr
      nlinarith only [mul_le_mul_of_nonneg_left
        (Real.log_le_self (Nat.cast_nonneg k)) (mul_nonneg hc.le (Nat.cast_nonneg k))]
    have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp ht
    have hcoef : 2*c*(10+ε)^2 < 1 := by
      dsimp [c]
      nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) hε.le]
    filter_upwards [hn.eventually (construct ε hε), hn.eventually_ge_atTop 1,
      eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with k hG hn1 hk hlog
    obtain ⟨G, htri, hα⟩ := hG
    change 1 ≤ Real.log (k : ℝ) at hlog
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (1 : ℝ) ≤ n k := by exact_mod_cast hn1
    have hf : 0 ≤ f k := div_nonneg (mul_nonneg hc.le (sq_nonneg _)) (by linarith)
    have hfloor : (n k : ℝ) ≤ f k := Nat.floor_le hf
    have hsize := (le_div_iff₀ (show 0 < Real.log k by linarith)).mp hfloor
    have hn2 : (n k : ℝ) ≤ (k : ℝ)^2 := by
      have hc1 : c ≤ 1 := by dsimp [c]; linarith
      nlinarith only [hsize, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (n k)),
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg (k : ℝ))]
    have hln : Real.log (n k) ≤ 2 * Real.log k := by
      simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < (n k : ℝ)) hn2
    have hnum : (n k : ℝ)*Real.log (n k) ≤ 2*c*(k : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (n k))]
    have hlt : (10+ε)*Real.sqrt ((n k : ℝ)*Real.log (n k)) < (k : ℝ) := by
      rw [mul_comm, ← lt_div_iff₀ (show 0 < 10+ε by linarith)]
      apply (Real.sqrt_lt' (by positivity)).mpr
      rw [div_pow, lt_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hnum (sq_nonneg (10+ε)),
        mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos (show 0 < (k : ℝ) by linarith))]
    have ha : indepNum G < k := by exact_mod_cast hα.trans_lt hlt
    have hR : n k < ramsey3 k := by
      by_contra! h
      exact ha.not_ge ((hasIndep_iff G k).mp (forcing_mono h (ramsey3_spec k) G htri))
    have hR' : (n k : ℝ) + 1 ≤ ramsey3 k := by exact_mod_cast hR
    exact (Nat.lt_floor_add_one (f k)).le.trans hR'
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc)
      (sq_nonneg _)) (Real.log_nonneg (by linarith))).trans (Nat.cast_nonneg _)

/-- Combining the two one-sided estimates with explicit positive constants. -/
theorem theta_of_lower
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (1 / 200 - ε) * (k : ℝ)^2 / Real.log k ≤ (ramsey3 k : ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k : ℕ in atTop,
      c₁ * (k : ℝ)^2 / Real.log k ≤ (ramsey3 k : ℝ) ∧
      (ramsey3 k : ℝ) ≤ c₂ * (k : ℝ)^2 / Real.log k := by
  refine ⟨1 / 400, 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [lower (1/400) (by norm_num), upper_proved.2 1 (by norm_num)] with k hl hu
  norm_num at hl hu ⊢
  exact ⟨hl, hu⟩

end RamseyR3kShort
