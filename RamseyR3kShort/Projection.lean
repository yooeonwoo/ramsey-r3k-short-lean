module

public import RamseyR3kShort.Concentration
import Mathlib.Tactic

@[expose] public section

/-!
# Sizes of projections (Lemma 4.1)

For a uniformly random map, a fixed set has a small image only with small probability,
and for two independent maps no set of a given size has a small image under both, except
on an event bounded by the union over all such sets.
-/

namespace RamseyR3kShort

/-! ## Projection bounds before rounding and taking logarithms -/

open Finset

namespace Projection
open FiniteProbability

variable {V A : Type*} [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] [DecidableEq A]

/-- Independent uniform choices of a base vertex for every vertex of a blow-up. -/
noncomputable def law (V A : Type*) [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] :
    Law (V → A) := product (fun _ : V => uniform A)

/-- All vertices of `I` project into a specified `J`. -/
def box (I : Finset V) (J : Finset A) : Finset (V → A) :=
  Fintype.piFinset (fun v => if v ∈ I then J else univ)

omit [DecidableEq A] in
theorem box_prob (I : Finset V) (J : Finset A) :
    (law V A).prob (box I J) = ((J.card : ℝ) / Fintype.card A)^I.card := by
  rw [law, box, prob_box]
  have he (v : V) : (uniform A).prob (if v ∈ I then J else univ) =
      if v ∈ I then (J.card : ℝ) / Fintype.card A else 1 := by
    by_cases h : v ∈ I <;> simp [h, Law.prob, uniform, Fintype.card_ne_zero, div_eq_mul_inv]
  simp_rw [he]
  rw [← prod_filter]
  simp [div_pow]

/-- Finite form of the one-color estimate in Lemma 4.1. -/
theorem small_image (I : Finset V) (a : ℕ) (ha : a ≤ Fintype.card A) :
    (law V A).prob (univ.filter (fun r : V → A => (I.image r).card ≤ a)) ≤
      ((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A)^I.card := by
  classical
  let fam := (univ : Finset A).powersetCard a
  have hsub : univ.filter (fun r : V → A => (I.image r).card ≤ a) ⊆ fam.biUnion (box I) := by
    intro r hr
    obtain ⟨J, hJ, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ (I.image r))
      (mem_filter.mp hr).2 (by simpa using ha)
    refine mem_biUnion.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro v
    split_ifs with h
    · exact hJ (mem_image_of_mem r h)
    · exact mem_univ _
  calc
    _ ≤ _ := (law V A).prob_mono hsub
    _ ≤ _ := (law V A).union_bound fam (box I)
    _ = _ := by
      calc
        _ = ∑ _J ∈ fam, ((a : ℝ) / Fintype.card A)^I.card := by
          apply sum_congr rfl
          intro J hJ
          rw [box_prob, (mem_powersetCard.mp hJ).2]
        _ = _ := by simp [fam]

/-- Independent red and blue maps have no common small projection except on an event
bounded by the union over all `K`-sets. -/
theorem small_both (K a : ℕ) (ha : a ≤ Fintype.card A) :
    let P := (law V A).independent (law V A)
    let E (I : Finset V) := univ.filter (fun r : V → A => (I.image r).card ≤ a)
    P.prob (((univ : Finset V).powersetCard K).biUnion (fun I => E I ×ˢ E I)) ≤
      ((Fintype.card V).choose K : ℝ) *
      (((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A)^K)^2 := by
  classical
  dsimp only
  apply (Law.union_bound _ _ _).trans
  calc
    _ ≤ ∑ _I ∈ (univ : Finset V).powersetCard K,
        (((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A)^K)^2 := by
      apply sum_le_sum
      intro I hI
      rw [Law.prob_independent, sq, ← (mem_powersetCard.mp hI).2]
      have h := small_image (A := A) I a ha
      exact mul_self_le_mul_self (sum_nonneg (fun r _ => (law V A).nonneg r)) h
    _ = _ := by simp

/-- Lemma 4.1 as a statement about events: some `K`-set has a small image under both of
two independent uniform maps. -/
theorem small_both_pr (K a : ℕ) (ha : a ≤ Fintype.card A) :
    ((law V A).independent (law V A)).pr (fun q : (V → A) × (V → A) =>
        ∃ I : Finset V, I.card = K ∧ (I.image q.1).card ≤ a ∧ (I.image q.2).card ≤ a) ≤
      ((Fintype.card V).choose K : ℝ) *
        (((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A) ^ K) ^ 2 := by
  classical
  rw [Law.pr_eq_prob]
  refine le_trans (Law.prob_mono _ fun q hq => ?_) (small_both (V := V) (A := A) K a ha)
  obtain ⟨I, hI, h1, h2⟩ := (mem_filter.mp hq).2
  exact mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hI⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩

omit [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] in
/-- A set with a large image contains a set of prescribed size on which the map is
injective. -/
theorem exists_injOn_subset (I : Finset V) (r : V → A) {s : ℕ} (hs : s ≤ (I.image r).card) :
    ∃ J ⊆ I, J.card = s ∧ Set.InjOn r (J : Set V) := by
  have h : Set.SurjOn r (I : Set V) (I.image r : Finset A) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨x, hx, rfl⟩
  obtain ⟨J, hJ, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn (I : Set V) (I.image r) h
  have hc : J.card = (I.image r).card :=
    (card_image_of_injOn hi).symm.trans (congrArg card he)
  obtain ⟨J', hJ', hc'⟩ := exists_subset_card_eq (hs.trans hc.ge)
  exact ⟨J', hJ'.trans hJ, hc', hi.mono (coe_subset.mpr hJ')⟩

end Projection
end RamseyR3kShort
