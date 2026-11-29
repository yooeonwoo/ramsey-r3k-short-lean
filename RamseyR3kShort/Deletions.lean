module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Counting closed pairs (Section 3)

Fix one colour: a base graph `H` on `Fin m` and a projection `π : Fin n → Fin m`. A pair of
vertices of a set `J` is *closed* when the two projections have a common neighbour in `H`;
such a pair is a candidate for a deleted edge of the other colour. This file contains the
deterministic part of Lemma 3.2. Closed pairs are fibre pairs or cherries over some base
vertex `x`, and the cherries are counted according to the number `d x` of vertices of `J`
lying over the neighbourhood of `x`:

* large values `d x > t₁` are handled by inclusion-exclusion and a codegree bound,
* medium values `t₂ < d x ≤ t₁` by a bound on the total of the `d x`,
* small values `d x ≤ t₂` by a hypothesis on the truncated cherry counts.
-/

namespace RamseyR3kShort.Deletions

open Finset

section Incidence

variable {V A : Type*} [DecidableEq V]

/-- First two terms of inclusion-exclusion, using a uniform codegree bound. -/
theorem incidence_le (T : Finset A) (X : A → Finset V) (b : ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (X i ∩ X j).card ≤ b) :
    ∑ i ∈ T, (X i).card ≤ (T.biUnion X).card + T.card.choose 2 * b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have ho : X i ∩ T.biUnion X = T.biUnion (fun j => X i ∩ X j) := by ext; simp; aesop
    have hcross : (X i ∩ T.biUnion X).card ≤ T.card * b := by
      rw [ho]
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _j ∈ T, b := sum_le_sum fun j hj => h i (mem_insert_self ..) j
          (mem_insert_of_mem hj) (fun e => hi (e.symm ▸ hj))
        _ = _ := by simp
    have hprev := ih (fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hcount := card_union_add_card_inter (X i) (T.biUnion X)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, add_mul]
    change (X i).card + ∑ j ∈ T, (X j).card ≤
      (X i ∪ T.biUnion X).card + (T.card * b + T.card.choose 2 * b)
    omega

end Incidence

variable {n m : ℕ}

/-- Strictly increasing pairs of vertices of `J`: one representative of each unordered pair. -/
def pairsLt (J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (J ×ˢ J).filter (fun e => e.1 < e.2)

theorem card_pairsLt (J : Finset (Fin n)) :
    ((pairsLt J).card : ℝ) = J.card * (J.card - 1) / 2 := by
  rw [pairsLt, card_product_filter_lt, Nat.cast_choose_two]

theorem card_pairsLt_le (J : Finset (Fin n)) : ((pairsLt J).card : ℝ) ≤ (J.card : ℝ) ^ 2 / 2 := by
  rw [card_pairsLt]
  nlinarith [(Nat.cast_nonneg J.card : (0 : ℝ) ≤ J.card)]

theorem mem_pairsLt {J : Finset (Fin n)} {e : Fin n × Fin n} :
    e ∈ pairsLt J ↔ e.1 ∈ J ∧ e.2 ∈ J ∧ e.1 < e.2 := by
  simp [pairsLt, and_assoc]

/-- Pairs of `J` inside a fibre of the projection. -/
def fiberPairs (π : Fin n → Fin m) (J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairsLt J).filter (fun e => π e.1 = π e.2)

theorem fiberPairs_eq_empty {π : Fin n → Fin m} {J : Finset (Fin n)}
    (hinj : Set.InjOn π (J : Set (Fin n))) : fiberPairs π J = ∅ := by
  refine filter_eq_empty_iff.mpr fun e he hf => ?_
  obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp he
  exact hlt.ne (hinj (mem_coe.mpr h1) (mem_coe.mpr h2) hf)

/-- Few pairs lie inside fibres when every fibre is small. -/
theorem fiberPairs_card_le (π : Fin n → Fin m) {φ : ℝ}
    (hφ : ∀ a, ((univ.filter (fun v => π v = a)).card : ℝ) ≤ φ) (J : Finset (Fin n)) :
    ((fiberPairs π J).card : ℝ) ≤ φ * J.card / 2 := by
  have hsub : fiberPairs π J ⊆ univ.biUnion (fun a => pairsLt (J.filter (fun v => π v = a))) := by
    intro e he
    obtain ⟨hp, hf⟩ := mem_filter.mp he
    obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp hp
    exact mem_biUnion.mpr ⟨π e.1, mem_univ _, mem_pairsLt.mpr
      ⟨mem_filter.mpr ⟨h1, rfl⟩, mem_filter.mpr ⟨h2, hf.symm⟩, hlt⟩⟩
  have h1 : ((fiberPairs π J).card : ℝ) ≤
      ∑ a, ((pairsLt (J.filter (fun v => π v = a))).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ a, ((pairsLt (J.filter (fun v => π v = a))).card : ℝ) ≤
      φ / 2 * (J.filter (fun v => π v = a)).card := by
    intro a
    have hk : ((J.filter (fun v => π v = a)).card : ℝ) ≤ φ :=
      le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ J))) (hφ a)
    have hk0 : (0 : ℝ) ≤ (J.filter (fun v => π v = a)).card := Nat.cast_nonneg _
    rw [card_pairsLt]
    nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hk)]
  have h3 : (∑ a, ((J.filter (fun v => π v = a)).card : ℝ)) = J.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := π) (s := J) (t := univ)
      (fun _ _ => mem_univ _)).symm
  calc _ ≤ ∑ a, φ / 2 * ((J.filter (fun v => π v = a)).card : ℝ) :=
        h1.trans (sum_le_sum fun a _ => h2 a)
    _ = φ * J.card / 2 := by
      rw [← mul_sum, h3]
      ring

section Classical

open scoped Classical

variable (H : SimpleGraph (Fin m)) (π : Fin n → Fin m)

/-- Number of vertices of `J` whose projection is adjacent to `x`. -/
noncomputable def dcount (J : Finset (Fin n)) (x : Fin m) : ℕ :=
  (J.filter (fun v => H.Adj x (π v))).card

/-- Pairs of `J` in distinct fibres whose projections are both adjacent to `x`. -/
noncomputable def cherry (J : Finset (Fin n)) (x : Fin m) : Finset (Fin n × Fin n) :=
  (pairsLt J).filter (fun e => π e.1 ≠ π e.2 ∧ H.Adj x (π e.1) ∧ H.Adj x (π e.2))

/-- Pairs of `J` whose projections have a common neighbour in the base graph. -/
noncomputable def closedPairs (J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairsLt J).filter (fun e => ∃ x, H.Adj x (π e.1) ∧ H.Adj x (π e.2))

/-- The cherry count at `x`, discarded when more than `t` vertices of `J` lie over the
neighbourhood of `x`. -/
noncomputable def smallCherries (t : ℝ) (J : Finset (Fin n)) (x : Fin m) : ℝ :=
  if (dcount H π J x : ℝ) ≤ t then ((cherry H π J x).card : ℝ) else 0

theorem cherry_card_le (J : Finset (Fin n)) (x : Fin m) :
    ((cherry H π J x).card : ℝ) ≤ (dcount H π J x : ℝ) ^ 2 / 2 := by
  have hsub : cherry H π J x ⊆ pairsLt (J.filter (fun v => H.Adj x (π v))) := by
    intro e he
    obtain ⟨hp, -, h1, h2⟩ := mem_filter.mp he
    obtain ⟨hj1, hj2, hlt⟩ := mem_pairsLt.mp hp
    exact mem_pairsLt.mpr ⟨mem_filter.mpr ⟨hj1, h1⟩, mem_filter.mpr ⟨hj2, h2⟩, hlt⟩
  calc ((cherry H π J x).card : ℝ)
      ≤ ((pairsLt (J.filter (fun v => H.Adj x (π v)))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := card_pairsLt_le _

theorem smallCherries_nonneg (t : ℝ) (J : Finset (Fin n)) (x : Fin m) :
    0 ≤ smallCherries H π t J x := by
  unfold smallCherries
  split_ifs <;> positivity

theorem smallCherries_le {t : ℝ} (ht : 0 ≤ t) (J : Finset (Fin n)) (x : Fin m) :
    smallCherries H π t J x ≤ t ^ 2 / 2 := by
  unfold smallCherries
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ dcount H π J x := Nat.cast_nonneg _
    exact (cherry_card_le H π J x).trans (by nlinarith)
  · positivity

/-- A closed pair lies in a fibre or is a cherry over some base vertex. -/
theorem closedPairs_card_le (J : Finset (Fin n)) :
    ((closedPairs H π J).card : ℝ) ≤
      (fiberPairs π J).card + ∑ x, ((cherry H π J x).card : ℝ) := by
  have hsub : closedPairs H π J ⊆ fiberPairs π J ∪ univ.biUnion (cherry H π J) := by
    intro e he
    obtain ⟨hp, x, h1, h2⟩ := mem_filter.mp he
    by_cases hf : π e.1 = π e.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hf⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨hp, hf, h1, h2⟩⟩)
  have := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  exact_mod_cast this

theorem dcount_le_card_filter (J : Finset (Fin n)) (x : Fin m) :
    dcount H π J x ≤ (univ.filter (fun v => H.Adj x (π v))).card :=
  card_le_card (filter_subset_filter _ (subset_univ J))

/-- On a set where the projection is injective, `dcount` is at most the base degree. -/
theorem dcount_le_of_injOn {J : Finset (Fin n)} (hinj : Set.InjOn π (J : Set (Fin n)))
    (x : Fin m) : dcount H π J x ≤ (univ.filter (fun z => H.Adj x z)).card := by
  unfold dcount
  rw [← card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ J)))]
  refine card_le_card fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩

/-- Two blown-up neighbourhoods meet in at most a base codegree times a fibre size. -/
theorem inter_card_le {φ β₀ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ : ∀ a, ((univ.filter (fun v => π v = a)).card : ℝ) ≤ φ) {x y : Fin m}
    (hc : ((univ.filter (fun z => H.Adj x z ∧ H.Adj y z)).card : ℝ) ≤ β₀)
    (J : Finset (Fin n)) :
    ((J.filter (fun v => H.Adj x (π v)) ∩ J.filter (fun v => H.Adj y (π v))).card : ℝ) ≤
      β₀ * φ := by
  set A := univ.filter (fun v : Fin n => H.Adj x (π v) ∧ H.Adj y (π v)) with hA
  set CN := univ.filter (fun z => H.Adj x z ∧ H.Adj y z) with hCN
  have hsub : J.filter (fun v => H.Adj x (π v)) ∩ J.filter (fun v => H.Adj y (π v)) ⊆ A := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have hAc : (A.card : ℝ) = ∑ z ∈ CN, ((A.filter (fun v => π v = z)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := π) (s := A) (t := CN)
      (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
  calc _ ≤ (A.card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = _ := hAc
    _ ≤ ∑ _z ∈ CN, φ := sum_le_sum fun z _ =>
        le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ A))) (hφ z)
    _ = CN.card * φ := by simp
    _ ≤ β₀ * φ := mul_le_mul_of_nonneg_right hc hφ0

/-- The deterministic core of Lemma 3.2: the total number of cherries over all base
vertices, split according to the size of `dcount`. -/
theorem sum_cherry_le {J : Finset (Fin n)} {b₀ : ℕ} {t₁ t₂ Y₀ β aS Dj : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 ≤ t₂) (ht : t₂ ≤ t₁) (hb₀ : b₀ ≤ m) (hY : Y₀ ≤ b₀ * t₂)
    (hβ : 0 ≤ β) (hDj : 0 ≤ Dj)
    (hM : ∀ B : Finset (Fin m), B.card = b₀ → (∑ x ∈ B, (dcount H π J x : ℝ)) < Y₀)
    (hS : (∑ x ∈ (J.image π)ᶜ, smallCherries H π t₂ J x) ≤ aS)
    (hcod : ∀ x y, x ≠ y →
      ((J.filter (fun v => H.Adj x (π v)) ∩ J.filter (fun v => H.Adj y (π v))).card : ℝ) ≤ β)
    (hD : ∀ x, (dcount H π J x : ℝ) ≤ Dj) :
    (∑ x, ((cherry H π J x).card : ℝ)) ≤
      Dj / 2 * (J.card + (Y₀ / t₁) ^ 2 * β / 2) + t₁ * Y₀ / 2 + J.card * t₂ ^ 2 / 2 + aS := by
  have hd0 : ∀ x, (0 : ℝ) ≤ dcount H π J x := fun x => Nat.cast_nonneg _
  have hq : ∀ x, ((cherry H π J x).card : ℝ) ≤ (dcount H π J x : ℝ) ^ 2 / 2 :=
    fun x => cherry_card_le H π J x
  set U := univ.filter (fun x => t₂ < (dcount H π J x : ℝ)) with hU
  set Lc := univ.filter (fun x => t₁ < (dcount H π J x : ℝ)) with hLc
  -- the vertices above the small threshold carry a bounded total
  have hA : (∑ x ∈ U, (dcount H π J x : ℝ)) < Y₀ := by
    rcases le_or_gt b₀ U.card with hle | hlt
    · obtain ⟨B, hBU, hBc⟩ := exists_subset_card_eq hle
      have h1 := hM B hBc
      have h2 : (b₀ : ℝ) * t₂ ≤ ∑ x ∈ B, (dcount H π J x : ℝ) := by
        rw [← hBc]
        calc (B.card : ℝ) * t₂ = ∑ _x ∈ B, t₂ := by simp
          _ ≤ ∑ x ∈ B, (dcount H π J x : ℝ) :=
            sum_le_sum fun x hx => (mem_filter.mp (hBU hx)).2.le
      linarith
    · obtain ⟨B, hUB, -, hBc⟩ :=
        exists_subsuperset_card_eq (subset_univ U) hlt.le (by simpa using hb₀)
      exact (sum_le_sum_of_subset_of_nonneg hUB (fun x _ _ => hd0 x)).trans_lt (hM B hBc)
  have hLU : Lc ⊆ U := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt ht (mem_filter.mp hx).2⟩
  -- few vertices are above the large threshold
  have hB1 : (Lc.card : ℝ) * t₁ ≤ ∑ x ∈ Lc, (dcount H π J x : ℝ) := by
    calc (Lc.card : ℝ) * t₁ = ∑ _x ∈ Lc, t₁ := by simp
      _ ≤ _ := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
  have hB2 : (∑ x ∈ Lc, (dcount H π J x : ℝ)) ≤ ∑ x ∈ U, (dcount H π J x : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hLU (fun x _ _ => hd0 x)
  have hB : (Lc.card : ℝ) ≤ Y₀ / t₁ := by
    rw [le_div_iff₀ ht₁]
    linarith
  -- inclusion-exclusion over the large vertices
  have hC : (∑ x ∈ Lc, (dcount H π J x : ℝ)) ≤ J.card + (Lc.card : ℝ) ^ 2 * β / 2 := by
    have hnat : ∑ x ∈ Lc, dcount H π J x ≤
        (Lc.biUnion (fun x => J.filter (fun v => H.Adj x (π v)))).card +
          Lc.card.choose 2 * ⌊β⌋₊ :=
      incidence_le Lc (fun x => J.filter (fun v => H.Adj x (π v))) ⌊β⌋₊
        (fun x _ y _ hxy => Nat.le_floor (hcod x y hxy))
    have hun : (Lc.biUnion (fun x => J.filter (fun v => H.Adj x (π v)))).card ≤ J.card :=
      card_le_card (biUnion_subset.mpr fun x _ => filter_subset _ _)
    have h1 : (∑ x ∈ Lc, (dcount H π J x : ℝ)) ≤
        (J.card : ℝ) + (Lc.card.choose 2 : ℝ) * (⌊β⌋₊ : ℝ) := by
      have := hnat.trans (Nat.add_le_add_right hun _)
      exact_mod_cast this
    have h2 : (Lc.card.choose 2 : ℝ) ≤ (Lc.card : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two]
      nlinarith [(Nat.cast_nonneg Lc.card : (0 : ℝ) ≤ Lc.card)]
    have h3 : (⌊β⌋₊ : ℝ) ≤ β := Nat.floor_le hβ
    have h4 : (Lc.card.choose 2 : ℝ) * (⌊β⌋₊ : ℝ) ≤ (Lc.card : ℝ) ^ 2 / 2 * β :=
      mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
    linarith
  -- each vertex is charged to its class
  have hpt : ∀ x, ((cherry H π J x).card : ℝ) ≤
      smallCherries H π t₂ J x + (if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) +
        (if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0) := by
    intro x
    have hx0 := hd0 x
    by_cases h2 : (dcount H π J x : ℝ) ≤ t₂
    · have hU' : x ∉ U := fun h => absurd (mem_filter.mp h).2 (not_lt.mpr h2)
      have hL' : x ∉ Lc := fun h => hU' (hLU h)
      have hs : smallCherries H π t₂ J x = ((cherry H π J x).card : ℝ) := by
        simp [smallCherries, h2]
      simp [hs, hU', hL']
    · have hU' : x ∈ U := mem_filter.mpr ⟨mem_univ _, not_le.mp h2⟩
      have hs : smallCherries H π t₂ J x = 0 := by simp [smallCherries, h2]
      by_cases h1 : (dcount H π J x : ℝ) ≤ t₁
      · have hL' : x ∉ Lc := fun h => absurd (mem_filter.mp h).2 (not_lt.mpr h1)
        have : ((cherry H π J x).card : ℝ) ≤ t₁ / 2 * (dcount H π J x : ℝ) :=
          (hq x).trans (by nlinarith)
        simpa [hs, hU', hL'] using this
      · have hL' : x ∈ Lc := mem_filter.mpr ⟨mem_univ _, not_le.mp h1⟩
        have h5 : ((cherry H π J x).card : ℝ) ≤ Dj / 2 * (dcount H π J x : ℝ) :=
          (hq x).trans (by nlinarith [hD x])
        have h6 : 0 ≤ t₁ / 2 * (dcount H π J x : ℝ) := by positivity
        simp only [hs, hU', hL', ite_true, zero_add]
        linarith
  have hsum1 : (∑ x, smallCherries H π t₂ J x) ≤ J.card * t₂ ^ 2 / 2 + aS := by
    rw [← sum_add_sum_compl (J.image π)]
    have : (∑ x ∈ J.image π, smallCherries H π t₂ J x) ≤ J.card * t₂ ^ 2 / 2 := by
      calc _ ≤ ∑ _x ∈ J.image π, t₂ ^ 2 / 2 :=
            sum_le_sum fun x _ => smallCherries_le H π ht₂ J x
        _ = (J.image π).card * (t₂ ^ 2 / 2) := by simp
        _ ≤ J.card * (t₂ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) (by positivity)
        _ = _ := by ring
    linarith
  have hsum2 : (∑ x, if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) ≤ t₁ * Y₀ / 2 := by
    rw [sum_ite_mem, univ_inter, ← mul_sum]
    nlinarith
  have hsum3 : (∑ x, if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0) ≤
      Dj / 2 * (J.card + (Y₀ / t₁) ^ 2 * β / 2) := by
    rw [sum_ite_mem, univ_inter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 : (Lc.card : ℝ) ^ 2 ≤ (Y₀ / t₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
    nlinarith
  calc (∑ x, ((cherry H π J x).card : ℝ))
      ≤ ∑ x, (smallCherries H π t₂ J x +
          (if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) +
          (if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0)) :=
        sum_le_sum fun x _ => hpt x
    _ = (∑ x, smallCherries H π t₂ J x) +
          (∑ x, if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) +
          ∑ x, if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0 := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ _ := by linarith

end Classical

end RamseyR3kShort.Deletions
