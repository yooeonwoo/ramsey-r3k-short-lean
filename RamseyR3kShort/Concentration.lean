module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Finite probability laws

The random construction of the paper lives on a finite sample space, so a probability
law is a table of nonnegative real weights with total mass one. This file develops
events, expectations, independent pairs and finite products of such laws, together with
the exponential Markov bound and a Chernoff estimate for sums of independent bounded
coordinates.
-/

namespace RamseyR3kShort.FiniteProbability

open Finset

/-- A probability law specified by its finite table of real weights. -/
structure Law (Ω : Type*) [Fintype Ω] where
  /-- The mass of each outcome. -/
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

variable {Ω : Type*} [Fintype Ω]

/-- Mass of a finite event. -/
noncomputable def Law.prob (P : Law Ω) (E : Finset Ω) : ℝ := ∑ x ∈ E, P.weight x

/-- Expectation of a real random variable. -/
noncomputable def Law.ev (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, P.weight x * f x

open scoped Classical in
/-- Probability of an event given as a predicate on outcomes. -/
noncomputable def Law.pr (P : Law Ω) (A : Ω → Prop) : ℝ := ∑ x, if A x then P.weight x else 0

theorem Law.prob_mono (P : Law Ω) {E F : Finset Ω} (h : E ⊆ F) : P.prob E ≤ P.prob F :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => P.nonneg x)

theorem Law.union_bound {ι : Type*} [DecidableEq Ω] (P : Law Ω) (t : Finset ι)
    (E : ι → Finset Ω) : P.prob (t.biUnion E) ≤ ∑ i ∈ t, P.prob (E i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Law.prob]
  | @insert i t hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have he := sum_union_inter (s₁ := E i) (s₂ := t.biUnion E) (f := P.weight)
    have hn := sum_nonneg (s := E i ∩ t.biUnion E) (fun x _ => P.nonneg x)
    unfold Law.prob at *
    linarith

theorem Law.pr_eq_prob (P : Law Ω) (A : Ω → Prop) [DecidablePred A] :
    P.pr A = P.prob (univ.filter A) := by
  unfold Law.pr Law.prob
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> rfl

/-! ## Expectations -/

theorem Law.ev_mono (P : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.ev f ≤ P.ev g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem Law.ev_nonneg (P : Law Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.ev f :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)

theorem Law.ev_const (P : Law Ω) (c : ℝ) : P.ev (fun _ => c) = c := by
  simp [Law.ev, ← sum_mul, P.total]

theorem Law.ev_add (P : Law Ω) (f g : Ω → ℝ) :
    P.ev (fun x => f x + g x) = P.ev f + P.ev g := by
  simp [Law.ev, mul_add, sum_add_distrib]

theorem Law.ev_const_mul (P : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    P.ev (fun x => c * f x) = c * P.ev f := by
  simp only [Law.ev, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem Law.ev_sum {κ : Type*} (P : Law Ω) (A : Finset κ) (f : κ → Ω → ℝ) :
    P.ev (fun x => ∑ k ∈ A, f k x) = ∑ k ∈ A, P.ev (f k) := by
  simp only [Law.ev, mul_sum]
  exact sum_comm

/-! ## Events -/

theorem Law.pr_nonneg (P : Law Ω) (A : Ω → Prop) : 0 ≤ P.pr A := by
  classical
  unfold Law.pr
  refine sum_nonneg fun x _ => ?_
  split_ifs
  · exact P.nonneg x
  · exact le_rfl

theorem Law.pr_mono (P : Law Ω) {A B : Ω → Prop} (h : ∀ x, A x → B x) : P.pr A ≤ P.pr B := by
  classical
  unfold Law.pr
  refine sum_le_sum fun x _ => ?_
  have := P.nonneg x
  by_cases hA : A x
  · simp [hA, h x hA]
  · by_cases hB : B x <;> simp [hA, hB, this]

theorem Law.pr_le_one (P : Law Ω) (A : Ω → Prop) : P.pr A ≤ 1 := by
  classical
  rw [← P.total]
  unfold Law.pr
  refine sum_le_sum fun x _ => ?_
  have := P.nonneg x
  split_ifs <;> simp [this]

theorem Law.pr_eq_zero (P : Law Ω) {A : Ω → Prop} (h : ∀ x, ¬ A x) : P.pr A = 0 := by
  simp [Law.pr, h]

theorem Law.pr_or_le (P : Law Ω) (A B : Ω → Prop) :
    P.pr (fun x => A x ∨ B x) ≤ P.pr A + P.pr B := by
  classical
  unfold Law.pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := P.nonneg x
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB, this]

/-- The union bound for a finite family of events. -/
theorem Law.pr_exists_le {ι : Type*} (P : Law Ω) (t : Finset ι) (A : ι → Ω → Prop) :
    P.pr (fun x => ∃ i ∈ t, A i x) ≤ ∑ i ∈ t, P.pr (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Law.pr]
  | @insert i t hi ih =>
    rw [sum_insert hi]
    refine (P.pr_mono (B := fun x => A i x ∨ ∃ j ∈ t, A j x) ?_).trans
      ((P.pr_or_le _ _).trans (add_le_add_right ih _))
    rintro x ⟨j, hj, hx⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl hx
    · exact Or.inr ⟨j, hj, hx⟩

/-- A uniform bound on each event of a finite family bounds the union. -/
theorem Law.pr_exists_le_card {ι : Type*} (P : Law Ω) (t : Finset ι) (A : ι → Ω → Prop)
    {c : ℝ} (h : ∀ i ∈ t, P.pr (A i) ≤ c) :
    P.pr (fun x => ∃ i ∈ t, A i x) ≤ t.card * c := by
  refine (P.pr_exists_le t A).trans ?_
  simpa using sum_le_sum h

/-- An event of probability below one fails at some outcome. -/
theorem Law.exists_not_of_pr_lt_one (P : Law Ω) {A : Ω → Prop} (h : P.pr A < 1) :
    ∃ x, ¬ A x := by
  classical
  by_contra! h'
  have : P.pr A = 1 := by simp [Law.pr, h', P.total]
  linarith

/-- Markov's inequality against a nonnegative witness function. -/
theorem Law.pr_mul_le_ev (P : Law Ω) {A : Ω → Prop} {f : Ω → ℝ} {c : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hA : ∀ x, A x → c ≤ f x) : P.pr A * c ≤ P.ev f := by
  classical
  unfold Law.pr Law.ev
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : A x
  · simpa [h] using mul_le_mul_of_nonneg_left (hA x h) (P.nonneg x)
  · simpa [h] using mul_nonneg (P.nonneg x) (hf x)

/-! ## Independent pairs -/

section Pair

variable {Ξ : Type*} [Fintype Ξ]

/-- Independent sampling from two finite laws. -/
noncomputable def Law.independent (P : Law Ω) (Q : Law Ξ) : Law (Ω × Ξ) where
  weight z := P.weight z.1 * Q.weight z.2
  nonneg z := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, Law.total]

theorem Law.prob_independent (P : Law Ω) (Q : Law Ξ) (E : Finset Ω) (F : Finset Ξ) :
    (P.independent Q).prob (E ×ˢ F) = P.prob E * Q.prob F := by
  simp [Law.prob, Law.independent, sum_product, sum_mul, mul_sum]
  exact sum_comm

/-- Probability in a product space, integrating the second coordinate first. -/
theorem Law.pr_independent (P : Law Ω) (Q : Law Ξ) (A : Ω × Ξ → Prop) :
    (P.independent Q).pr A = P.ev (fun x => Q.pr (fun y => A (x, y))) := by
  classical
  unfold Law.pr Law.ev
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by simp [Law.independent]

/-- Probability in a product space, integrating the first coordinate first. -/
theorem Law.pr_independent' (P : Law Ω) (Q : Law Ξ) (A : Ω × Ξ → Prop) :
    (P.independent Q).pr A = Q.ev (fun y => P.pr (fun x => A (x, y))) := by
  classical
  unfold Law.pr Law.ev
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by simp [Law.independent, mul_comm]

theorem Law.pr_independent_le_left (P : Law Ω) (Q : Law Ξ) {A : Ω × Ξ → Prop} {c : ℝ}
    (h : ∀ x, Q.pr (fun y => A (x, y)) ≤ c) : (P.independent Q).pr A ≤ c := by
  rw [P.pr_independent]
  exact (P.ev_mono h).trans_eq (P.ev_const c)

theorem Law.pr_independent_le_right (P : Law Ω) (Q : Law Ξ) {A : Ω × Ξ → Prop} {c : ℝ}
    (h : ∀ y, P.pr (fun x => A (x, y)) ≤ c) : (P.independent Q).pr A ≤ c := by
  rw [P.pr_independent']
  exact (Q.ev_mono h).trans_eq (Q.ev_const c)

theorem Law.pr_independent_fst (P : Law Ω) (Q : Law Ξ) (A : Ω → Prop) :
    (P.independent Q).pr (fun z => A z.1) = P.pr A := by
  rw [P.pr_independent']
  exact Q.ev_const (P.pr A)

theorem Law.pr_independent_snd (P : Law Ω) (Q : Law Ξ) (A : Ξ → Prop) :
    (P.independent Q).pr (fun z => A z.2) = Q.pr A := by
  rw [P.pr_independent]
  exact P.ev_const (Q.pr A)

theorem Law.ev_independent_snd (P : Law Ω) (Q : Law Ξ) (f : Ξ → ℝ) :
    (P.independent Q).ev (fun z => f z.2) = Q.ev f := by
  unfold Law.ev
  rw [Fintype.sum_prod_type]
  simp only [Law.independent, mul_assoc, ← mul_sum, ← sum_mul, P.total, one_mul]

/-- Exchanging the two coordinates preserves probabilities. -/
theorem Law.pr_independent_swap (P : Law Ω) (Q : Law Ξ) (A : Ξ × Ω → Prop) :
    (P.independent Q).pr (fun z => A z.swap) = (Q.independent P).pr A := by
  rw [P.pr_independent, Q.pr_independent']
  rfl

/-- An event that only involves the second coordinates of two independent pairs. -/
theorem Law.pr_independent_snd_snd {Ω' Ξ' : Type*} [Fintype Ω'] [Fintype Ξ'] (P : Law Ω)
    (Q : Law Ξ) (P' : Law Ω') (Q' : Law Ξ') (A : Ξ × Ξ' → Prop) :
    ((P.independent Q).independent (P'.independent Q')).pr (fun z => A (z.1.2, z.2.2)) =
      (Q.independent Q').pr A := by
  rw [Law.pr_independent, Law.pr_independent]
  have h1 : ∀ c : Ω × Ξ, (P'.independent Q').pr (fun c' => A (c.2, c'.2)) =
      Q'.pr (fun y => A (c.2, y)) :=
    fun c => Law.pr_independent_snd P' Q' (fun y => A (c.2, y))
  simp only [h1]
  exact Law.ev_independent_snd P Q (fun x => Q'.pr (fun y => A (x, y)))

end Pair

/-! ## Finite products -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Finite independent product law with possibly different coordinate spaces. -/
noncomputable def product (P : ∀ i, Law (α i)) : Law (∀ i, α i) where
  weight x := ∏ i, (P i).weight (x i)
  nonneg _ := prod_nonneg (fun i _ => (P i).nonneg _)
  total := by rw [← Fintype.prod_sum]; simp [Law.total]

/-- Cylinder probability factors over the coordinates. -/
theorem prob_box (P : ∀ i, Law (α i)) (E : ∀ i, Finset (α i)) :
    (product P).prob (Fintype.piFinset E) = ∏ i, (P i).prob (E i) := by
  classical
  unfold Law.prob product
  exact (Finset.prod_univ_sum E _).symm

/-- A sum over the product space of a product of coordinate functions factors. -/
theorem sum_prod_coord (h : ∀ i, α i → ℝ) :
    (∑ z : ∀ i, α i, ∏ i, h i (z i)) = ∏ i, ∑ x, h i x := by
  rw [Fintype.prod_sum]

/-- The generating function for a sum of independent finite coordinates. -/
theorem mgf_product (P : ∀ i, Law (α i)) (X : ∀ i, α i → ℝ) (tilt : ℝ) :
    (product P).ev (fun z => Real.exp (tilt * ∑ i, X i (z i))) =
      ∏ i, (P i).ev (fun x => Real.exp (tilt * X i x)) := by
  simp only [Law.ev, product, mul_sum, Real.exp_sum, ← prod_mul_distrib, Fintype.prod_sum]

end Product

/-- The real-weight Bernoulli law, with `true` designating a present edge. -/
noncomputable def bernoulli (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Law Bool where
  weight b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp.1, sub_nonneg.mpr hp.2]
  total := by simp

/-- Uniform distribution on a nonempty finite vertex set. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem bernoulli_ev (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : Bool → ℝ) :
    (bernoulli p hp).ev f = p * f true + (1 - p) * f false := by
  simp [Law.ev, bernoulli]

/-! ## Exponential tail bounds -/

/-- The exponential Markov bound. -/
theorem markov_exp (P : Law Ω) (X : Ω → ℝ) {tilt : ℝ} (htilt : 0 ≤ tilt) (a : ℝ) :
    P.pr (fun x => a ≤ X x) * Real.exp (tilt * a) ≤ P.ev (fun x => Real.exp (tilt * X x)) :=
  P.pr_mul_le_ev (fun _ => (Real.exp_pos _).le)
    (fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx htilt))

/-- A unit-interval variable lies below the chord of the exponential. -/
theorem exp_chord {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Real.exp x ≤ 1 + (Real.exp 1 - 1) * x := by
  have hh := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simp at hh
  linarith

/-- The generating function of a variable in `[0,b]` at tilt `1/b` is controlled by its mean. -/
theorem mgf_le_of_bounded (P : Law Ω) {Y : Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hY : ∀ x, Y x ∈ Set.Icc 0 b) :
    P.ev (fun x => Real.exp (b⁻¹ * Y x)) ≤ Real.exp ((Real.exp 1 - 1) / b * P.ev Y) := by
  set c := (Real.exp 1 - 1) / b
  calc
    _ ≤ P.ev (fun x => 1 + c * Y x) := by
      refine P.ev_mono fun x => ?_
      have hx' : Y x / b ∈ Set.Icc 0 1 :=
        ⟨div_nonneg (hY x).1 hb.le, (div_le_one hb).mpr (hY x).2⟩
      simpa [c, div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm] using exp_chord hx'
    _ = 1 + c * P.ev Y := by rw [P.ev_add, P.ev_const, P.ev_const_mul]
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (c * P.ev Y)

/-- Chernoff bound for a sum of independent coordinates with values in `[0,b]`, in terms
of an upper bound `μ` for the mean. -/
theorem bounded_sum_tail {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (P : ∀ i, Law (α i)) (X : ∀ i, α i → ℝ) {b : ℝ} (hb : 0 < b)
    (hX : ∀ i x, X i x ∈ Set.Icc 0 b) {μ : ℝ} (hμ : ∑ i, (P i).ev (X i) ≤ μ) (a : ℝ) :
    (product P).pr (fun z => a ≤ ∑ i, X i (z i)) ≤
      Real.exp (((Real.exp 1 - 1) * μ - a) / b) := by
  have he : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hh := markov_exp (product P) (fun z => ∑ i, X i (z i)) (inv_nonneg.mpr hb.le) a
  rw [mgf_product] at hh
  have hm := prod_le_prod₀ (s := univ)
    (fun i _ => (P i).ev_nonneg (fun x => (Real.exp_pos (b⁻¹ * X i x)).le))
    (fun i _ => mgf_le_of_bounded (P i) hb (hX i))
  rw [← Real.exp_sum, ← mul_sum] at hm
  have := (le_div_iff₀ (Real.exp_pos _)).mpr (hh.trans hm)
  refine this.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (Real.exp 1 - 1) / b * ∑ i, (P i).ev (X i) ≤ (Real.exp 1 - 1) / b * μ :=
    mul_le_mul_of_nonneg_left hμ (div_nonneg he hb.le)
  have h2 : ((Real.exp 1 - 1) * μ - a) / b = (Real.exp 1 - 1) / b * μ - b⁻¹ * a := by
    field_simp
  linarith

end RamseyR3kShort.FiniteProbability
