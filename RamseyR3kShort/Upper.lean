module

public import RamseyR3kShort.Shearer
public import RamseyR3kShort.Ramsey
import Mathlib.Tactic

@[expose] public section

/-!
# Shearer's upper bound for `R(3,k)` (Corollary 5.2)

The weights satisfy `d * f(d) ≥ log d - O(1)`, so `⌊k / f(k)⌋` vertices force a triangle or
an independent set of size `k`. This shows that the Ramsey number is well defined and at
most `(1 + ε) k² / log k` for large `k`.
-/

namespace RamseyR3kShort

open Filter Finset

/-- A shifted multiple of the degree weight dominates a logarithm up to a constant. -/
theorem log_le_weight (d : ℕ) (hd : 2 ≤ d) :
    Real.log ((d : ℝ) + 3) - 5 ≤ ((d : ℝ) - 1) * shearerF d := by
  induction d, hd using Nat.le_induction with
  | base =>
    norm_num [shearerF]
    linarith [Real.log_le_self (by norm_num : 0 ≤ (5 : ℝ))]
  | succ d hd ih =>
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hinc : Real.log ((d : ℝ) + 4) - Real.log (d + 3) ≤ 1 / (d + 3 : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans
      field_simp
      linarith
    have hgain : 1 / ((d : ℝ) + 3) ≤ (d : ℝ) * shearerF (d+1) - ((d : ℝ)-1)*shearerF d := by
      apply (div_le_iff₀ (by positivity)).mpr
      apply le_of_mul_le_mul_left (a := ((d : ℝ)+1)^2+1) _ (by positivity)
      have h := congrArg (fun z : ℝ => (d : ℝ)*((d : ℝ)+3)*z) (shearerF_step d)
      have hpos := shearerF_pos d
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hpos.le]
    push_cast
    rw [show (d : ℝ) + 1 + 3 = d + 4 by ring]
    linarith

/-- The floor of `k / f(k)` is a forcing order, including the case `k = 0`. -/
theorem floor_forces (k : ℕ) (G : SimpleGraph (Fin ⌊(k : ℝ) / shearerF k⌋₊)) :
    ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k := by
  classical
  by_contra! hc
  obtain ⟨hg, hk⟩ := hc
  rw [hasIndep_iff, not_le] at hk
  have hdk (v) : G.degree v ≤ k := (degree_le_indepNum G hg v).trans hk.le
  have ha := (sum_le_sum (s := univ) fun v _ => shearerF_antitone (hdk v)).trans
    (shearer_bound_proved G hg)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  have hfloor := (div_lt_iff₀ (shearerF_pos k)).mp (Nat.lt_floor_add_one ((k : ℝ) / shearerF k))
  have hf : shearerF k ≤ 1 := shearerF_antitone (Nat.zero_le k)
  have hi : (indepNum G : ℝ) + 1 ≤ k := by exact_mod_cast hk
  linarith

/-- The infimum defining `ramsey3` is attained. -/
theorem ramsey3_spec (k : ℕ) :
    ∀ G : SimpleGraph (Fin (ramsey3 k)), ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k :=
  Nat.sInf_mem (s := {N | ∀ G : SimpleGraph (Fin N), ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k})
    ⟨_, floor_forces k⟩

/-- A logarithmic Ramsey bound with the asymptotic coefficient one. -/
theorem upper_proved :
    (∀ k : ℕ, Set.Nonempty {N : ℕ | ∀ G : SimpleGraph (Fin N),
      ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k}) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (ramsey3 k : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / Real.log k := by
  refine ⟨fun k => ⟨_, floor_forces k⟩, ?_⟩
  intro ε hε
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (5 + 5 / ε)] with k hk hl
  change 5 + 5 / ε ≤ Real.log k at hl
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlog' : Real.log (k : ℝ) ≤ Real.log ((k : ℝ)+3) :=
    Real.strictMonoOn_log.monotoneOn (by simpa using (by linarith : 0 < (k : ℝ)))
      (by simp; positivity) (by linarith)
  have hweight : Real.log k - 5 ≤ (k : ℝ) * shearerF k := by
    linarith [log_le_weight k hk, shearerF_pos k]
  have hmargin : 5 ≤ ε * (Real.log k - 5) := by
    have := (div_le_iff₀ hε).mp (show 5 / ε ≤ Real.log k - 5 from by linarith)
    linarith
  have hcoef : Real.log k ≤ (1 + ε) * ((k : ℝ) * shearerF k) := by
    nlinarith [mul_le_mul_of_nonneg_left hweight (show 0 ≤ 1 + ε by positivity)]
  have hN : ramsey3 k ≤ ⌊(k : ℝ) / shearerF k⌋₊ := Nat.sInf_le (floor_forces k)
  calc
    (ramsey3 k : ℝ) ≤ (⌊(k : ℝ) / shearerF k⌋₊ : ℝ) := by exact_mod_cast hN
    _ ≤ k / shearerF k := Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (shearerF_pos k).le)
    _ ≤ _ := by
      rw [div_le_iff₀ (shearerF_pos k)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      nlinarith only [mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (α := ℝ) k)]

end RamseyR3kShort
