module

public import RamseyR3kShort.Independence
import Mathlib.Tactic

@[expose] public section

/-!
# Ordered Bernoulli exposure

Independent edge bits are revealed in an order compatible with a rank function. Before a
bit is revealed, the earlier bits decide whether it is *eligible*. The event that every
eligible bit is absent and that at least `q` bits are eligible has probability at most
`(1 - p) ^ q`. No conditioning on later bits is involved: the bound is obtained from the
martingale that multiplies by `(1 - p)⁻¹` at every eligible absent bit and vanishes at an
eligible present bit.
-/

namespace RamseyR3kShort.Exposure

open Finset FiniteProbability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- Lemma 4.2 in abstract form. The eligibility of the bit `i` may depend only on the bits
of strictly smaller rank. -/
theorem exposure_bound {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp1 : p < 1) (rk : ι → ℕ)
    (elig : ι → (ι → Bool) → Prop)
    (hadapt : ∀ i u u', (∀ j, rk j < rk i → u j = u' j) → (elig i u ↔ elig i u')) (q : ℕ) :
    (product (fun _ : ι => bernoulli p hp)).pr
        (fun u => (∀ i, elig i u → u i = false) ∧ q ≤ (univ.filter (fun i => elig i u)).card) ≤
      (1 - p) ^ q := by
  set P := product (fun _ : ι => bernoulli p hp) with hP
  have h1p : 0 < 1 - p := by linarith
  have hinv : 1 ≤ (1 - p)⁻¹ := (one_le_inv₀ h1p).mpr (by linarith [hp.1])
  let g : ι → (ι → Bool) → ℝ := fun i u =>
    if elig i u then (if u i = true then 0 else (1 - p)⁻¹) else 1
  have hg0 : ∀ i u, 0 ≤ g i u := fun i u => by
    simp only [g]
    split_ifs <;> positivity
  -- the martingale has expectation one over any set of processed coordinates
  have key : ∀ S : Finset ι, P.ev (fun u => ∏ i ∈ S, g i u) = 1 := by
    intro S
    induction S using Finset.induction_on_max_value rk with
    | empty => simp [Law.ev, P.total]
    | insert a S haS hmax ih =>
      rw [hP, ev_resample _ a, ← hP, ← ih]
      congr 1
      funext u
      have hS : ∀ b, ∏ i ∈ S, g i (Function.update u a b) = ∏ i ∈ S, g i u := by
        intro b
        refine prod_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => haS (h ▸ hi)
        have he : elig i (Function.update u a b) ↔ elig i u := by
          refine hadapt i _ _ fun j hj => ?_
          have hja : j ≠ a := by
            rintro rfl
            exact absurd (hmax i hi) (not_le.mpr hj)
          exact Function.update_of_ne hja _ _
        simp only [g, he, Function.update_of_ne hia]
      have ha : ∀ b, elig a (Function.update u a b) ↔ elig a u := by
        intro b
        refine hadapt a _ _ fun j hj => ?_
        have hja : j ≠ a := by
          rintro rfl
          exact lt_irrefl _ hj
        exact Function.update_of_ne hja _ _
      have hgt : g a (Function.update u a true) = if elig a u then 0 else 1 := by
        simp only [g, ha, Function.update_self]
        simp
      have hgf : g a (Function.update u a false) = if elig a u then (1 - p)⁻¹ else 1 := by
        simp only [g, ha, Function.update_self]
        simp
      rw [bernoulli_ev]
      simp only [prod_insert haS, hS]
      rw [hgt, hgf]
      by_cases he : elig a u
      · simp only [he, ite_true]
        rw [zero_mul, mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul]
      · simp only [he, ite_false]
        ring
  have hM := key univ
  -- Markov's inequality against the martingale
  have hmark := P.pr_mul_le_ev (A := fun u => (∀ i, elig i u → u i = false) ∧
      q ≤ (univ.filter (fun i => elig i u)).card) (f := fun u => ∏ i, g i u)
      (c := ((1 - p)⁻¹) ^ q) (fun u => prod_nonneg fun i _ => hg0 i u) (by
    rintro u ⟨habs, hq⟩
    have hval : ∏ i, g i u = ((1 - p)⁻¹) ^ (univ.filter (fun i => elig i u)).card := by
      rw [← prod_const, prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases he : elig i u
      · simp [g, he, habs i he]
      · simp [g, he]
    rw [hval]
    exact pow_le_pow_right₀ hinv hq)
  rw [hM, inv_pow] at hmark
  have hpos : 0 < (1 - p) ^ q := pow_pos h1p q
  calc P.pr _ = P.pr _ * ((1 - p) ^ q)⁻¹ * (1 - p) ^ q := by
        field_simp
    _ ≤ 1 * (1 - p) ^ q := mul_le_mul_of_nonneg_right hmark hpos.le
    _ = _ := one_mul _

end RamseyR3kShort.Exposure
