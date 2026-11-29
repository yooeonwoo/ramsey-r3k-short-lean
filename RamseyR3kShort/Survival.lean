module

public import RamseyR3kShort.GoodEvent
public import RamseyR3kShort.Exposure
import Mathlib.Tactic

@[expose] public section

/-!
# Ordered exposure of a candidate independent set (Lemma 4.2)

Fix a vertex set `J` on which the red projection is injective. After revealing both
projections and the blue base graph, the red bits are exposed in order of their smaller
endpoint. A red base pair spanned by `J` is eligible when the corresponding pair of
vertices has no common blue neighbour and no common red neighbour below both endpoints;
this is decided by earlier bits. If `J` is independent in the final graph, every eligible
bit is absent, because the red edge would survive both deletion rules. On the good event
the number of eligible pairs is at least the number of pairs of `J` minus the closed
pairs, so the event has probability at most `(1 - p)` to that power.
-/

namespace RamseyR3kShort.Construction

open Finset Deletions FiniteProbability

variable {n m : ℕ}

/-- The total bound on closed pairs of both colours inside a set on which the exposed
colour is injective. -/
noncomputable def Thr.closedCap (θ : Thr) : ℝ :=
  θ.φ * θ.s / 2 + θ.cherryCap θ.D + θ.cherryCap θ.Db

/-- The number of red bits that are forced to be absent. -/
noncomputable def Thr.forced (θ : Thr) : ℕ :=
  ⌊(θ.s : ℝ) * (θ.s - 1) / 2 - θ.closedCap⌋₊

open scoped Classical in
/-- Lemma 4.2 with the projections and the blue base graph fixed. -/
theorem pr_indep_red (θ : Thr) (hv : θ.Valid m) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp1 : p < 1)
    (J : Finset (Fin n)) (hJ : J.card = θ.s) (πR : Fin n → Fin m) (cB : Color n m) :
    (edgeLaw m p hp).pr (fun uR => Set.InjOn πR (J : Set (Fin n)) ∧
        (realization ((uR, πR), cB)).IsIndepSet (J : Set (Fin n)) ∧
        Good₁ θ (baseGraph uR) πR ∧ Good₁ θ (baseGraph cB.1) cB.2) ≤
      (1 - p) ^ θ.forced := by
  by_cases hinj : Set.InjOn πR (J : Set (Fin n))
  swap
  · rw [Law.pr_eq_zero _ fun u h => hinj h.1]
    exact pow_nonneg (by linarith) _
  let elig : Coord m → (Coord m → Bool) → Prop := fun e u =>
    ∃ v ∈ J, ∃ w ∈ J, πR v < πR w ∧ e = (πR v, πR w) ∧
      (∀ x, ¬ ((baseGraph cB.1).Adj x (cB.2 v) ∧ (baseGraph cB.1).Adj x (cB.2 w))) ∧
      (∀ x, x < πR v → ¬ ((baseGraph u).Adj x (πR v) ∧ (baseGraph u).Adj x (πR w)))
  let rk : Coord m → ℕ := fun e => (e.1 : ℕ)
  have hstep : ∀ e u u', (∀ j, rk j < rk e → u j = u' j) → elig e u → elig e u' := by
    rintro e u u' h ⟨v, hv, w, hw, hlt, he, hB, hR⟩
    refine ⟨v, hv, w, hw, hlt, he, hB, fun x hx hadj => hR x hx ?_⟩
    have h1 : u (x, πR v) = u' (x, πR v) := h (x, πR v) (by
      simp only [rk, he]
      exact Fin.lt_def.mp hx)
    have h2 : u (x, πR w) = u' (x, πR w) := h (x, πR w) (by
      simp only [rk, he]
      exact Fin.lt_def.mp hx)
    rw [baseGraph_adj, baseGraph_adj, key_of_lt hx, key_of_lt (hx.trans hlt)] at hadj ⊢
    rw [h1, h2]
    exact hadj
  have hadapt : ∀ e u u', (∀ j, rk j < rk e → u j = u' j) → (elig e u ↔ elig e u') :=
    fun e u u' h => ⟨hstep e u u' h, hstep e u' u fun j hj => (h j hj).symm⟩
  have hexp := Exposure.exposure_bound hp hp1 rk elig hadapt θ.forced
  refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) hexp
  obtain ⟨-, hI, hGR, hGB⟩ := hu
  refine ⟨?_, ?_⟩
  · -- an eligible present bit would be a surviving red edge inside `J`
    rintro e ⟨v, hv, w, hw, hlt, he, hB, hR⟩
    by_contra hne
    have htrue : u e = true := by simpa using hne
    have hvw : v ≠ w := fun h => hlt.ne (congrArg πR h)
    refine hI (mem_coe.mpr hv) (mem_coe.mpr hw) hvw (Or.inl ⟨?_, ?_, ?_⟩)
    · exact ⟨hlt.ne, by rw [key_of_lt hlt, ← he]; exact htrue⟩
    · exact fun z h1 _ h2 h3 => hR (πR z) h1 ⟨h2, h3⟩
    · exact fun z h1 h2 => hB (cB.2 z) ⟨h1, h2⟩
  · -- every pair of `J` that is not closed gives an eligible bit
    set CB := closedPairs (baseGraph cB.1) cB.2 J with hCB
    set CR := closedPairs (baseGraph u) πR J with hCR
    let ψ : Fin n × Fin n → Coord m := fun e => key (πR e.1) (πR e.2)
    have hψ : Set.InjOn ψ ((pairsLt J \ (CB ∪ CR) : Finset (Fin n × Fin n)) : Set _) := by
      intro e he e' he' h
      obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp (mem_sdiff.mp (mem_coe.mp he)).1
      obtain ⟨h1', h2', hlt'⟩ := mem_pairsLt.mp (mem_sdiff.mp (mem_coe.mp he')).1
      rcases key_eq_key_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (hinj (mem_coe.mpr h1) (mem_coe.mpr h1') ha)
          (hinj (mem_coe.mpr h2) (mem_coe.mpr h2') hb)
      · have e1 := hinj (mem_coe.mpr h1) (mem_coe.mpr h2') ha
        have e2 := hinj (mem_coe.mpr h2) (mem_coe.mpr h1') hb
        rw [e1, e2] at hlt
        exact absurd hlt (lt_asymm hlt')
    have himg : ∀ i ∈ (pairsLt J \ (CB ∪ CR)).image ψ, elig i u := by
      intro i hi
      obtain ⟨e, he, rfl⟩ := mem_image.mp hi
      obtain ⟨hp', hnot⟩ := mem_sdiff.mp he
      obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp hp'
      have hnB : ∀ x, ¬ ((baseGraph cB.1).Adj x (cB.2 e.1) ∧ (baseGraph cB.1).Adj x (cB.2 e.2)) :=
        fun x hx => hnot (mem_union_left _ (mem_filter.mpr ⟨hp', x, hx⟩))
      have hnR : ∀ x, ¬ ((baseGraph u).Adj x (πR e.1) ∧ (baseGraph u).Adj x (πR e.2)) :=
        fun x hx => hnot (mem_union_right _ (mem_filter.mpr ⟨hp', x, hx⟩))
      have hne : πR e.1 ≠ πR e.2 := fun h =>
        hlt.ne (hinj (mem_coe.mpr h1) (mem_coe.mpr h2) h)
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨e.1, h1, e.2, h2, hl, key_of_lt hl, hnB, fun x _ => hnR x⟩
      · refine ⟨e.2, h2, e.1, h1, hl, ?_, fun x hx => hnB x hx.symm, fun x _ hx => hnR x hx.symm⟩
        simp only [ψ]
        rw [key_comm, key_of_lt hl]
    have hcard : ∀ inst : DecidablePred fun i => elig i u,
        (pairsLt J \ (CB ∪ CR)).card ≤ (@Finset.filter _ (fun i => elig i u) inst univ).card := by
      intro inst
      rw [← card_image_of_injOn hψ]
      exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, himg i hi⟩
    have hsd : (pairsLt J).card ≤ (pairsLt J \ (CB ∪ CR)).card + (CB.card + CR.card) := by
      have h1 := le_card_sdiff (CB ∪ CR) (pairsLt J)
      have h2 := card_union_le CB CR
      omega
    have hB : (CB.card : ℝ) ≤ θ.φ * θ.s / 2 + θ.cherryCap θ.D :=
      closedPairs_le_of_good hv hGB hJ
    have hR : (CR.card : ℝ) ≤ θ.cherryCap θ.Db :=
      closedPairs_le_of_good_injOn hv hGR hJ hinj
    have hP := card_pairsLt J
    rw [hJ] at hP
    refine Nat.floor_le_of_le (le_trans ?_ (Nat.cast_le.mpr (hcard _)))
    have h3 : ((pairsLt J).card : ℝ) ≤
        ((pairsLt J \ (CB ∪ CR)).card : ℝ) + ((CB.card : ℝ) + (CR.card : ℝ)) := by
      exact_mod_cast hsd
    unfold Thr.closedCap
    linarith

/-- The good event for a sample: both colours are good and every `K`-set has a large
projection in one of the colours (Lemma 4.1). -/
def ProjOK (θ : Thr) (K : ℕ) (πR πB : Fin n → Fin m) : Prop :=
  ∀ I : Finset (Fin n), I.card = K → θ.s ≤ (I.image πR).card ∨ θ.s ≤ (I.image πB).card

/-- The good event of the whole construction. -/
def Good (θ : Thr) (K : ℕ) (z : Sample n m) : Prop :=
  Good₁ θ (baseGraph z.1.1) z.1.2 ∧ Good₁ θ (baseGraph z.2.1) z.2.2 ∧
    ProjOK θ K z.1.2 z.2.2

theorem Good.swap {θ : Thr} {K : ℕ} {z : Sample n m} (h : Good θ K z) : Good θ K z.swap :=
  ⟨h.2.1, h.1, fun I hI => (h.2.2 I hI).symm⟩

/-- Lemma 4.2 for the red colour: a set on which the red projection is injective is
independent, jointly with the good event, with small probability. -/
theorem pr_red_event (θ : Thr) (hv : θ.Valid m) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hp1 : p < 1) (K : ℕ) (J : Finset (Fin n)) (hJ : J.card = θ.s) :
    (sampleLaw n m p hp).pr (fun z => Set.InjOn z.1.2 (J : Set (Fin n)) ∧
        (realization z).IsIndepSet (J : Set (Fin n)) ∧ Good θ K z) ≤ (1 - p) ^ θ.forced := by
  classical
  refine Law.pr_independent_le_right _ _ fun cB => ?_
  refine Law.pr_independent_le_right _ _ fun πR => ?_
  refine le_trans (Law.pr_mono _ fun uR h => ?_) (pr_indep_red θ hv hp hp1 J hJ πR cB)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Lemma 4.2 for the blue colour, by the symmetry of the construction. -/
theorem pr_blue_event (θ : Thr) (hv : θ.Valid m) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hp1 : p < 1) (K : ℕ) (J : Finset (Fin n)) (hJ : J.card = θ.s) :
    (sampleLaw n m p hp).pr (fun z => Set.InjOn z.2.2 (J : Set (Fin n)) ∧
        (realization z).IsIndepSet (J : Set (Fin n)) ∧ Good θ K z) ≤ (1 - p) ^ θ.forced := by
  have hswap := Law.pr_independent_swap (colorLaw n m p hp) (colorLaw n m p hp)
    (fun z : Sample n m => Set.InjOn z.1.2 (J : Set (Fin n)) ∧
      (realization z).IsIndepSet (J : Set (Fin n)) ∧ Good θ K z)
  refine le_trans (Law.pr_mono _ fun z h => ?_) (hswap.trans_le (pr_red_event θ hv hp hp1 K J hJ))
  exact ⟨h.1, by rw [realization_swap]; exact h.2.1, h.2.2.swap⟩

end RamseyR3kShort.Construction
