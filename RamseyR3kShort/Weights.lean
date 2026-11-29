module

public import RamseyR3kShort.Defs
import Mathlib.Tactic

@[expose] public section

/-!
# Shearer's weight function

Elementary properties of the recursively defined weights `shearerF`: positivity,
monotonicity, and convexity in the form that successive drops decrease.
-/

namespace RamseyR3kShort

/-- The defining recurrence with the denominator cleared. -/
theorem shearerF_step (d : ℕ) :
    (((d : ℝ) + 1)^2 + 1) * shearerF (d + 1) =
      1 + ((d : ℝ)^2 + d) * shearerF d := by
  rw [shearerF]
  field_simp
  ring

/-- A rational lower envelope used to control the first and second differences. -/
theorem shearerF_envelope (d : ℕ) : 3 ≤ (2 * (d : ℝ) + 5) * shearerF d := by
  induction d with
  | zero => norm_num [shearerF]
  | succ d ih =>
    push_cast
    have h := shearerF_step d
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg (sub_nonneg.mpr ih) (show 0 ≤ (d : ℝ)^2 + d by positivity)
    apply le_of_mul_le_mul_left (a := ((d : ℝ) + 1)^2 + 1) _ (by positivity)
    nlinarith [congrArg (fun t : ℝ => (2 * (d : ℝ) + 7) * t) h,
      sq_nonneg (d : ℝ)]

/-- The degree weight is positive. -/
theorem shearerF_pos (d : ℕ) : 0 < shearerF d := by
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (d : ℝ) + 5 by positivity) h
  linarith [shearerF_envelope d]

/-- The degree weight decreases with the degree. -/
theorem shearerF_antitone : Antitone shearerF := by
  apply antitone_nat_of_succ_le
  intro d
  apply le_of_mul_le_mul_left (a := ((d : ℝ) + 1)^2 + 1) _ (by positivity)
  rw [shearerF_step]
  nlinarith [shearerF_envelope d, shearerF_pos d,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (shearerF_pos d).le]

/-- The successive drops in weight decrease. -/
theorem shearerF_drop_antitone : Antitone (fun d => shearerF d - shearerF (d + 1)) := by
  apply antitone_nat_of_succ_le
  intro d
  have h := shearerF_step d
  have h' := shearerF_step (d+1)
  push_cast at h'
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hf := shearerF_pos d
  have he := sub_nonneg.mpr (shearerF_envelope d)
  apply le_of_mul_le_mul_left
    (a := (((d : ℝ) + 1)^2 + 1) * (((d : ℝ) + 2)^2 + 1)) _ (by positivity)
  nlinarith only [congrArg (fun x : ℝ => (((d : ℝ)+1)^2+1)*x) h',
    congrArg (fun x : ℝ => (2*(((d : ℝ)+2)^2+1)-(((d : ℝ)+1)^2+(d+1)))*x) h,
    mul_nonneg hd he, he, mul_nonneg hd hf.le, hf.le, shearerF_envelope d]

/-- Total gain on dropping the degree from `b` to `a`. -/
theorem shearerF_gain {a b : ℕ} (hab : a ≤ b) :
    (b - a : ℕ) * (shearerF (b - 1) - shearerF b) ≤ shearerF a - shearerF b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    by_cases h : b = a
    · subst b
      simp
    have hb : 0 < b := by omega
    have hdrop := shearerF_drop_antitone (show b - 1 ≤ b by omega)
    simp only [Nat.sub_add_cancel hb] at hdrop
    rw [Nat.succ_sub_one, Nat.succ_sub hab, Nat.cast_succ, add_mul, one_mul]
    linarith [mul_le_mul_of_nonneg_left hdrop (Nat.cast_nonneg (α := ℝ) (b-a))]

end RamseyR3kShort
