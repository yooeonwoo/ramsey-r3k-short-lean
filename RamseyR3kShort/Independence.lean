module

public import RamseyR3kShort.Concentration
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic

@[expose] public section

/-!
# Independence of functions of disjoint coordinate blocks

For a finite product law, two random variables that depend on disjoint sets of
coordinates are independent. The proof glues two independent samples along a set of
coordinates, an operation that preserves the product weights. Consequences are a
Chernoff bound for sums of bounded variables supported on disjoint blocks, the marginal
law of a single coordinate, and the identity that resampling one coordinate does not
change an expectation.
-/

namespace RamseyR3kShort.FiniteProbability

open Finset

section GlueDef

variable {ι : Type*} {α : ι → Type*}

open scoped Classical in
/-- Take the coordinates in `S` from `z` and all other coordinates from `z'`. -/
noncomputable def glue (S : Set ι) (z z' : ∀ i, α i) : ∀ i, α i :=
  fun i => if i ∈ S then z i else z' i

theorem glue_apply_of_mem {S : Set ι} (z z' : ∀ i, α i) {i : ι} (hi : i ∈ S) :
    glue S z z' i = z i := by
  simp [glue, hi]

theorem glue_apply_of_notMem {S : Set ι} (z z' : ∀ i, α i) {i : ι} (hi : i ∉ S) :
    glue S z z' i = z' i := by
  simp [glue, hi]

theorem glue_glue (S : Set ι) (z z' : ∀ i, α i) :
    glue S (glue S z z') (glue S z' z) = z := by
  funext i
  by_cases hi : i ∈ S <;> simp [glue, hi]

end GlueDef

section Glue

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Exchanging the coordinates outside `S` of two samples preserves the joint weight. -/
theorem weight_glue (P : ∀ i, Law (α i)) (S : Set ι) (z z' : ∀ i, α i) :
    (product P).weight (glue S z z') * (product P).weight (glue S z' z) =
      (product P).weight z * (product P).weight z' := by
  simp only [product, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [glue, hi, mul_comm]

/-- Gluing two independent samples produces a sample of the same product law. -/
theorem ev_glue (P : ∀ i, Law (α i)) (S : Set ι) (F : (∀ i, α i) → ℝ) :
    (∑ z, ∑ z', (product P).weight z * (product P).weight z' * F (glue S z z')) =
      (product P).ev F := by
  let σ : (∀ i, α i) × (∀ i, α i) → (∀ i, α i) × (∀ i, α i) :=
    fun q => (glue S q.1 q.2, glue S q.2 q.1)
  have hσ : Function.Involutive σ := fun q => by
    simp only [σ, glue_glue]
  have h1 : (∑ z, ∑ z', (product P).weight z * (product P).weight z' * F (glue S z z')) =
      ∑ q : (∀ i, α i) × (∀ i, α i),
        (product P).weight q.1 * (product P).weight q.2 * F (glue S q.1 q.2) :=
    (Fintype.sum_prod_type'
      (fun z z' => (product P).weight z * (product P).weight z' * F (glue S z z'))).symm
  rw [h1, ← Equiv.sum_comp (hσ.toPerm σ)]
  have h2 : ∀ q : (∀ i, α i) × (∀ i, α i),
      (product P).weight (hσ.toPerm σ q).1 * (product P).weight (hσ.toPerm σ q).2 *
        F (glue S (hσ.toPerm σ q).1 (hσ.toPerm σ q).2) =
      (product P).weight q.1 * (product P).weight q.2 * F q.1 := by
    intro q
    simp only [Function.Involutive.coe_toPerm, σ, glue_glue, weight_glue]
  rw [Fintype.sum_congr _ _ h2, Fintype.sum_prod_type]
  unfold Law.ev
  refine sum_congr rfl fun z _ => ?_
  calc (∑ y, (product P).weight z * (product P).weight y * F z)
      = (product P).weight z * F z * ∑ y, (product P).weight y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = _ := by rw [(product P).total, mul_one]

/-- Random variables depending on disjoint sets of coordinates are uncorrelated. -/
theorem ev_mul_of_dependsOn (P : ∀ i, Law (α i)) {f g : (∀ i, α i) → ℝ} {S T : Set ι}
    (hf : DependsOn f S) (hg : DependsOn g T) (hST : Disjoint S T) :
    (product P).ev (fun z => f z * g z) = (product P).ev f * (product P).ev g := by
  rw [← ev_glue P S (fun z => f z * g z)]
  unfold Law.ev
  rw [sum_mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
  have h1 : f (glue S z z') = f z := hf fun i hi => glue_apply_of_mem z z' hi
  have h2 : g (glue S z z') = g z' :=
    hg fun i hi => glue_apply_of_notMem z z' (Set.disjoint_right.mp hST hi)
  rw [h1, h2]
  ring

/-- The expectation of a product of variables supported on pairwise disjoint blocks. -/
theorem ev_prod_of_dependsOn (P : ∀ i, Law (α i)) {κ : Type*} (A : Finset κ)
    (f : κ → (∀ i, α i) → ℝ) (S : κ → Set ι) (hf : ∀ k ∈ A, DependsOn (f k) (S k))
    (hS : (A : Set κ).PairwiseDisjoint S) :
    (product P).ev (fun z => ∏ k ∈ A, f k z) = ∏ k ∈ A, (product P).ev (f k) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Law.ev, (product P).total]
  | @insert a A ha ih =>
    simp only [prod_insert ha]
    have hdep : DependsOn (fun z => ∏ k ∈ A, f k z) (⋃ k ∈ A, S k) := by
      intro x y hxy
      refine prod_congr rfl fun k hk => ?_
      exact hf k (mem_insert_of_mem hk) fun i hi => hxy i (Set.mem_biUnion hk hi)
    have hdisj : Disjoint (S a) (⋃ k ∈ A, S k) := by
      refine Set.disjoint_iUnion₂_right.mpr fun k hk => ?_
      exact hS (mem_coe.mpr (mem_insert_self a A)) (mem_coe.mpr (mem_insert_of_mem hk))
        (fun h => ha (h ▸ hk))
    rw [ev_mul_of_dependsOn P (hf a (mem_insert_self a A)) hdep hdisj]
    rw [ih (fun k hk => hf k (mem_insert_of_mem hk))
      (hS.subset (by simp [Set.subset_insert]))]

/-- Chernoff bound for a sum of variables with values in `[0,b]` that depend on pairwise
disjoint blocks of coordinates, in terms of an upper bound `μ` for the mean. -/
theorem block_tail (P : ∀ i, Law (α i)) {κ : Type*} (A : Finset κ)
    (Y : κ → (∀ i, α i) → ℝ) (S : κ → Set ι) (hdep : ∀ k ∈ A, DependsOn (Y k) (S k))
    (hS : (A : Set κ).PairwiseDisjoint S) {b : ℝ} (hb : 0 < b)
    (hY : ∀ k ∈ A, ∀ z, Y k z ∈ Set.Icc 0 b) {μ : ℝ}
    (hμ : ∑ k ∈ A, (product P).ev (Y k) ≤ μ) (a : ℝ) :
    (product P).pr (fun z => a ≤ ∑ k ∈ A, Y k z) ≤
      Real.exp (((Real.exp 1 - 1) * μ - a) / b) := by
  classical
  have he : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  -- replace each variable by its truncation, which is bounded everywhere
  let Y' : κ → (∀ i, α i) → ℝ := fun k z => if k ∈ A then Y k z else 0
  have hY' : ∀ k z, Y' k z ∈ Set.Icc 0 b := fun k z => by
    by_cases hk : k ∈ A
    · simpa [Y', hk] using hY k hk z
    · simpa [Y', hk] using hb.le
  have hh := markov_exp (product P) (fun z => ∑ k ∈ A, Y k z) (inv_nonneg.mpr hb.le) a
  have hfac : (product P).ev (fun z => Real.exp (b⁻¹ * ∑ k ∈ A, Y k z)) =
      ∏ k ∈ A, (product P).ev (fun z => Real.exp (b⁻¹ * Y k z)) := by
    rw [← ev_prod_of_dependsOn P A (fun k z => Real.exp (b⁻¹ * Y k z)) S
      (fun k hk x y hxy => by simp only [hdep k hk hxy]) hS]
    congr 1
    funext z
    rw [mul_sum, Real.exp_sum]
  rw [hfac] at hh
  have hm : (∏ k ∈ A, (product P).ev (fun z => Real.exp (b⁻¹ * Y k z))) ≤
      ∏ k ∈ A, Real.exp ((Real.exp 1 - 1) / b * (product P).ev (Y k)) := by
    refine prod_le_prod₀ (fun k _ => (product P).ev_nonneg fun z => (Real.exp_pos _).le)
      (fun k hk => ?_)
    have := mgf_le_of_bounded (product P) hb (hY' k)
    simpa [Y', hk] using this
  rw [← Real.exp_sum, ← mul_sum] at hm
  have := (le_div_iff₀ (Real.exp_pos _)).mpr (hh.trans hm)
  refine this.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (Real.exp 1 - 1) / b * ∑ k ∈ A, (product P).ev (Y k) ≤ (Real.exp 1 - 1) / b * μ :=
    mul_le_mul_of_nonneg_left hμ (div_nonneg he hb.le)
  have h2 : ((Real.exp 1 - 1) * μ - a) / b = (Real.exp 1 - 1) / b * μ - b⁻¹ * a := by
    field_simp
  linarith

end Glue

section Homogeneous

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]

/-- The law of one coordinate of a product of laws on a common space. -/
theorem ev_coord (P : ι → Law α) (i : ι) (g : α → ℝ) :
    (product P).ev (fun z => g (z i)) = (P i).ev g := by
  have h1 : ∀ z : ι → α, (product P).weight z * g (z i) =
      ∏ j, ((P j).weight (z j) * if j = i then g (z j) else 1) := by
    intro z
    rw [prod_mul_distrib, prod_ite_eq' univ i (fun j => g (z j))]
    simp [product]
  unfold Law.ev
  rw [Fintype.sum_congr _ _ h1,
    sum_prod_coord (fun j x => (P j).weight x * if j = i then g x else 1)]
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, (P j).total]
  · intro h
    exact absurd (mem_univ i) h

/-- Two distinct coordinates of a product law are independent. -/
theorem ev_coord_mul (P : ι → Law α) {i j : ι} (hij : i ≠ j) (g h : α → ℝ) :
    (product P).ev (fun z => g (z i) * h (z j)) = (P i).ev g * (P j).ev h := by
  rw [← ev_coord P i g, ← ev_coord P j h]
  refine ev_mul_of_dependsOn P (S := {i}) (T := {j}) ?_ ?_ (by simpa using hij)
  · intro x y hxy
    simp only [hxy i rfl]
  · intro x y hxy
    simp only [hxy j rfl]

/-- Resampling one coordinate of a product law preserves expectations. -/
theorem ev_resample (P : ι → Law α) (i : ι) (F : (ι → α) → ℝ) :
    (product P).ev F =
      (product P).ev (fun z => (P i).ev (fun b => F (Function.update z i b))) := by
  have hg : ∀ z z' : ι → α, glue {j | j ≠ i} z z' = Function.update z i (z' i) := by
    intro z z'
    funext j
    by_cases hj : j = i
    · subst hj
      simp [glue]
    · simp [glue, hj]
  rw [← ev_glue P {j | j ≠ i} F]
  simp only [Law.ev]
  refine sum_congr rfl fun z _ => ?_
  have := ev_coord P i (fun b => F (Function.update z i b))
  simp only [Law.ev] at this
  rw [← this, mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  rw [hg]
  ring

end Homogeneous

end RamseyR3kShort.FiniteProbability
