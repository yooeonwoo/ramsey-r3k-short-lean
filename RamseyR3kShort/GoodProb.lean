module

public import RamseyR3kShort.GoodEvent
import Mathlib.Tactic

@[expose] public section

/-!
# Probability of the good event

Each component of the good event for one colour fails with small probability. Fibres,
base degrees, blown-up neighbourhoods and the medium class are weighted edge counts and
use the Chernoff bound for independent coordinates (Lemma 3.1 and the medium class of
Lemma 3.2). Codegrees and the small class are sums of variables supported on disjoint
blocks of edge bits and use the block version.
-/

namespace RamseyR3kShort.Construction

open Finset Deletions FiniteProbability

variable {n m : ℕ}

/-- Lemma 3.1, fibres: some fibre exceeds `φ` with small probability. -/
theorem pr_not_fiberOK (θ : Thr) (n m : ℕ) [NeZero m] :
    (mapLaw n m).pr (fun π => ¬ FiberOK θ π) ≤
      m * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) := by
  have hone : ∀ a : Fin m,
      (mapLaw n m).pr (fun π => θ.φ ≤ ((univ.filter (fun v => π v = a)).card : ℝ)) ≤
        Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) := by
    intro a
    have hmean : ∑ _v : Fin n, (uniform (Fin m)).ev (fun y => if y = a then (1 : ℝ) else 0) ≤
        (n : ℝ) / m := by
      simp [Law.ev, uniform, div_eq_mul_inv]
    have := bounded_sum_tail (fun _ : Fin n => uniform (Fin m))
      (fun _ y => if y = a then (1 : ℝ) else 0) (b := 1) one_pos
      (fun _ y => by by_cases h : y = a <;> simp [h]) hmean θ.φ
    simp only [div_one] at this
    refine le_trans ((product fun _ : Fin n => uniform (Fin m)).pr_mono fun π hπ => ?_) this
    rwa [natCast_card_filter] at hπ
  refine le_trans ((mapLaw n m).pr_mono (B := fun π => ∃ a ∈ (univ : Finset (Fin m)),
    θ.φ ≤ ((univ.filter (fun v => π v = a)).card : ℝ)) fun π h => ?_) ?_
  · simp only [FiberOK, not_forall, not_le] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, mem_univ _, ha.le⟩
  · simpa using (mapLaw n m).pr_exists_le_card univ _ fun a _ => hone a

section Classical

open scoped Classical

/-- Base degrees: some base vertex has degree above `Db` with small probability. -/
theorem pr_not_degOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (edgeLaw m p hp).pr (fun u => ¬ DegOK θ (baseGraph u)) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) := by
  have hone : ∀ x : Fin m, (edgeLaw m p hp).pr
      (fun u => θ.Db ≤ ((univ.filter (fun z => (baseGraph u).Adj x z)).card : ℝ)) ≤
        Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) := by
    intro x
    have := wdeg_tail hp {x} (fun _ => 1) (fun _ => zero_le_one) one_pos (fun _ => le_rfl)
      (μ := p * m) (by simp) θ.Db
    simp only [sum_singleton, mul_one] at this
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    rwa [natCast_card_filter] at hu
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u => ∃ x ∈ (univ : Finset (Fin m)),
    θ.Db ≤ ((univ.filter (fun z => (baseGraph u).Adj x z)).card : ℝ)) fun u h => ?_) ?_
  · simp only [DegOK, not_forall, not_le] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, mem_univ _, hx.le⟩
  · simpa using (edgeLaw m p hp).pr_exists_le_card univ _ fun x _ => hone x

/-- Lemma 3.1, neighbourhoods: given small fibres, some blown-up neighbourhood exceeds `D`
with small probability. -/
theorem pr_not_XOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {π : Fin n → Fin m}
    (hπ : FiberOK θ π) (hφ : 0 < θ.φ) :
    (edgeLaw m p hp).pr (fun u => ¬ XOK θ (baseGraph u) π) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) := by
  have hsum : (∑ z : Fin m, ((univ.filter (fun v => π v = z)).card : ℝ)) = n := by
    have := card_eq_sum_card_fiberwise (f := π) (s := (univ : Finset (Fin n))) (t := univ)
      (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have hone : ∀ x : Fin m, (edgeLaw m p hp).pr
      (fun u => θ.D ≤ ((univ.filter (fun v => (baseGraph u).Adj x (π v))).card : ℝ)) ≤
        Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) := by
    intro x
    have := wdeg_tail hp {x} (fun z => ((univ.filter (fun v => π v = z)).card : ℝ))
      (fun _ => Nat.cast_nonneg _) hφ hπ (μ := p * n) (by simp [hsum]) θ.D
    simp only [sum_singleton] at this
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    have h := dcount_eq_sum (baseGraph u) π univ x
    simp only [dcount] at h
    rwa [h] at hu
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u => ∃ x ∈ (univ : Finset (Fin m)),
    θ.D ≤ ((univ.filter (fun v => (baseGraph u).Adj x (π v))).card : ℝ)) fun u h => ?_) ?_
  · simp only [XOK, not_forall, not_le] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, mem_univ _, hx.le⟩
  · simpa using (edgeLaw m p hp).pr_exists_le_card univ _ fun x _ => hone x

/-- Lemma 3.2, medium class: given small fibres, with small probability some `s`-set `J`
and some `b₀` base vertices see at least `Y₀` vertices of `J` in total. -/
theorem pr_not_MOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {π : Fin n → Fin m}
    (hπ : FiberOK θ π) (hφ : 0 < θ.φ) :
    (edgeLaw m p hp).pr (fun u => ¬ MOK θ (baseGraph u) π) ≤
      (n.choose θ.s) * ((m.choose θ.b₀) *
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ))) := by
  have hone : ∀ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      ∀ B ∈ (univ : Finset (Fin m)).powersetCard θ.b₀,
      (edgeLaw m p hp).pr (fun u => θ.Y₀ ≤ ∑ x ∈ B, (dcount (baseGraph u) π J x : ℝ)) ≤
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ)) := by
    intro J hJ B hB
    have hJc := (mem_powersetCard.mp hJ).2
    have hBc := (mem_powersetCard.mp hB).2
    have hsum : (∑ z : Fin m, ((J.filter (fun v => π v = z)).card : ℝ)) = θ.s := by
      have := card_eq_sum_card_fiberwise (f := π) (s := J) (t := univ) (fun _ _ => mem_univ _)
      rw [hJc] at this
      exact_mod_cast this.symm
    have hω : ∀ z : Fin m, ((J.filter (fun v => π v = z)).card : ℝ) ≤ θ.φ := by
      intro z
      have h1 : (J.filter (fun v => π v = z)).card ≤ (univ.filter (fun v => π v = z)).card :=
        card_le_card (filter_subset_filter _ (subset_univ J))
      exact le_trans (by exact_mod_cast h1) (hπ z)
    have := wdeg_tail hp B (fun z => ((J.filter (fun v => π v = z)).card : ℝ))
      (fun _ => Nat.cast_nonneg _) hφ hω
      (μ := p * (θ.b₀ * θ.s)) (by rw [hsum, hBc]) θ.Y₀
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    simpa only [dcount_eq_sum] using hu
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u =>
    ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      ∃ B ∈ (univ : Finset (Fin m)).powersetCard θ.b₀,
        θ.Y₀ ≤ ∑ x ∈ B, (dcount (baseGraph u) π J x : ℝ)) fun u h => ?_) ?_
  · simp only [MOK, not_forall, not_lt] at h
    obtain ⟨J, B, hJ, hB, h⟩ := h
    exact ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJ⟩, B,
      mem_powersetCard.mpr ⟨subset_univ _, hB⟩, h⟩
  · have h1 := (edgeLaw m p hp).pr_exists_le_card ((univ : Finset (Fin n)).powersetCard θ.s)
      (fun J u => ∃ B ∈ (univ : Finset (Fin m)).powersetCard θ.b₀,
        θ.Y₀ ≤ ∑ x ∈ B, (dcount (baseGraph u) π J x : ℝ))
      (c := (m.choose θ.b₀) *
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ)))
      (fun J hJ => by
        simpa using (edgeLaw m p hp).pr_exists_le_card
          ((univ : Finset (Fin m)).powersetCard θ.b₀) _ fun B hB => hone J hJ B hB)
    simpa using h1

/-- The indicator of an edge bit. -/
noncomputable def bit (b : Bool) : ℝ := if b = true then 1 else 0

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by
  unfold bit
  split_ifs <;> norm_num

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  unfold bit
  split_ifs <;> norm_num

/-- Two distinct edge bits are both present with probability `p ^ 2`. -/
theorem ev_bit_mul {p : ℝ} (hp : p ∈ Set.Icc 0 1) {e₁ e₂ : Coord m} (h : e₁ ≠ e₂) :
    (edgeLaw m p hp).ev (fun u => bit (u e₁) * bit (u e₂)) = p ^ 2 := by
  rw [edgeLaw, ev_coord_mul _ h, bernoulli_ev]
  simp [bit, sq]

/-- Base codegrees: two distinct base vertices have at least `β₀` common neighbours with
small probability. -/
theorem pr_not_codegOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (edgeLaw m p hp).pr (fun u => ¬ CodegOK θ (baseGraph u)) ≤
      (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) := by
  have hone : ∀ x y : Fin m, x ≠ y → (edgeLaw m p hp).pr (fun u => θ.β₀ ≤
      ((univ.filter (fun z => (baseGraph u).Adj x z ∧ (baseGraph u).Adj y z)).card : ℝ)) ≤
        Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) := by
    intro x y hxy
    let A : Finset (Fin m) := ({x, y} : Finset (Fin m))ᶜ
    let Y : Fin m → (Coord m → Bool) → ℝ := fun z u => bit (u (key x z)) * bit (u (key y z))
    let S : Fin m → Set (Coord m) := fun z => {key x z, key y z}
    have hdep : ∀ z ∈ A, DependsOn (Y z) (S z) := by
      intro z _ u u' h
      simp only [Y, h (key x z) (by simp [S]), h (key y z) (by simp [S])]
    have hS : (A : Set (Fin m)).PairwiseDisjoint S := by
      intro z hz z' hz' hne
      have hz1 : z ≠ x ∧ z ≠ y := by
        constructor <;>
        · rintro rfl
          simp [A] at hz
      refine Set.disjoint_left.mpr fun e he he' => ?_
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
      rcases he with rfl | rfl <;> rcases he' with h | h
      · exact hne (key_left_inj.mp h)
      · rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hxy h1
        · exact hz1.2 h2
      · rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hxy h1.symm
        · exact hz1.1 h2
      · exact hne (key_left_inj.mp h)
    have hY : ∀ z ∈ A, ∀ u, Y z u ∈ Set.Icc 0 1 := fun z _ u =>
      ⟨mul_nonneg (bit_nonneg _) (bit_nonneg _), by
        nlinarith [bit_nonneg (u (key x z)), bit_le_one (u (key x z)),
          bit_nonneg (u (key y z)), bit_le_one (u (key y z))]⟩
    have hmean : ∑ z ∈ A, (edgeLaw m p hp).ev (Y z) ≤ m * p ^ 2 := by
      have h1 : ∀ z ∈ A, (edgeLaw m p hp).ev (Y z) = p ^ 2 := by
        intro z _
        refine ev_bit_mul hp fun h => ?_
        rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hxy h1
        · exact hxy (h1.trans h2)
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)
      have : A.card ≤ m := (card_le_univ A).trans_eq (by simp)
      exact_mod_cast this
    have := block_tail (fun _ : Coord m => bernoulli p hp) A Y S hdep hS one_pos hY hmean θ.β₀
    simp only [div_one] at this
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    have hcard : (univ.filter (fun z => (baseGraph u).Adj x z ∧ (baseGraph u).Adj y z)) =
        A.filter (fun z => u (key x z) = true ∧ u (key y z) = true) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, baseGraph_adj, A, mem_compl, mem_insert,
        mem_singleton, not_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨fun h => h1 h.symm, fun h => h3 h.symm⟩, h2, h4⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩
        exact ⟨⟨fun h => h1 h.symm, h2⟩, fun h => h3 h.symm, h4⟩
    rw [hcard, natCast_card_filter] at hu
    refine hu.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    by_cases h1 : u (key x z) = true <;> by_cases h2 : u (key y z) = true <;>
      simp [Y, bit, h1, h2]
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u =>
    ∃ q ∈ (univ : Finset (Fin m × Fin m)).filter (fun q => q.1 ≠ q.2), θ.β₀ ≤
      ((univ.filter (fun z => (baseGraph u).Adj q.1 z ∧ (baseGraph u).Adj q.2 z)).card : ℝ))
    fun u h => ?_) ?_
  · simp only [CodegOK, not_forall, not_le] at h
    obtain ⟨x, y, hxy, h⟩ := h
    exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy⟩, h.le⟩
  · refine le_trans ((edgeLaw m p hp).pr_exists_le_card _ _
      fun q hq => hone q.1 q.2 (mem_filter.mp hq).2) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : ((univ : Finset (Fin m × Fin m)).filter (fun q => q.1 ≠ q.2)).card ≤ m ^ 2 :=
      (card_le_univ _).trans_eq (by simp [sq])
    exact_mod_cast this

/-- Lemma 3.2, small class: with small probability some `s`-set has truncated cherry
counts, over the base vertices outside its projection, totalling at least `aS`. -/
theorem pr_not_SOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (π : Fin n → Fin m)
    (ht₂ : 0 < θ.t₂) :
    (edgeLaw m p hp).pr (fun u => ¬ SOK θ (baseGraph u) π) ≤
      (n.choose θ.s) *
        Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) - θ.aS) /
          (θ.t₂ ^ 2 / 2)) := by
  have hone : ∀ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      (edgeLaw m p hp).pr (fun u => θ.aS ≤
        ∑ x ∈ (J.image π)ᶜ, smallCherries (baseGraph u) π θ.t₂ J x) ≤
        Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) - θ.aS) /
          (θ.t₂ ^ 2 / 2)) := by
    intro J hJ
    have hJc := (mem_powersetCard.mp hJ).2
    let T : Finset (Fin m) := J.image π
    let Y : Fin m → (Coord m → Bool) → ℝ :=
      fun x u => smallCherries (baseGraph u) π θ.t₂ J x
    let S : Fin m → Set (Coord m) := fun x => {e | ∃ z ∈ T, e = key x z}
    have hadj : ∀ x, ∀ u u' : Coord m → Bool, (∀ e ∈ S x, u e = u' e) → ∀ v ∈ J,
        ((baseGraph u).Adj x (π v) ↔ (baseGraph u').Adj x (π v)) := by
      intro x u u' h v hv
      simp only [baseGraph_adj, h (key x (π v)) ⟨π v, mem_image_of_mem π hv, rfl⟩]
    have hdep : ∀ x ∈ Tᶜ, DependsOn (Y x) (S x) := by
      intro x _ u u' h
      have hd : dcount (baseGraph u) π J x = dcount (baseGraph u') π J x := by
        unfold dcount
        congr 1
        exact filter_congr fun v hv => hadj x u u' h v hv
      have hc : cherry (baseGraph u) π J x = cherry (baseGraph u') π J x := by
        unfold cherry
        refine filter_congr fun e he => ?_
        obtain ⟨h1, h2, -⟩ := mem_pairsLt.mp he
        rw [hadj x u u' h e.1 h1, hadj x u u' h e.2 h2]
      simp only [Y, smallCherries, hd, hc]
    have hS : ((Tᶜ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S := by
      intro x hx x' hx' hne
      have hxT : x ∉ T := by simpa using hx
      refine Set.disjoint_left.mpr fun e he he' => ?_
      obtain ⟨z, -, rfl⟩ := he
      obtain ⟨z', hz', h⟩ := he'
      rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hne h1
      · exact hxT (h1 ▸ hz')
    have hY : ∀ x ∈ Tᶜ, ∀ u, Y x u ∈ Set.Icc 0 (θ.t₂ ^ 2 / 2) := fun x _ u =>
      ⟨smallCherries_nonneg _ _ _ _ _, smallCherries_le _ _ ht₂.le _ _⟩
    have hmean : ∑ x ∈ Tᶜ, (edgeLaw m p hp).ev (Y x) ≤ m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2) := by
      have h1 : ∀ x ∈ Tᶜ, (edgeLaw m p hp).ev (Y x) ≤ (θ.s : ℝ) ^ 2 / 2 * p ^ 2 := by
        intro x hx
        have hxT : x ∉ T := by simpa using hx
        -- dominate the truncated count by a sum of products of two distinct bits
        have hdom : ∀ u, Y x u ≤ ∑ e ∈ pairsLt J,
            if π e.1 ≠ π e.2 then bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0 := by
          intro u
          have h2 : Y x u ≤ ((cherry (baseGraph u) π J x).card : ℝ) := by
            simp only [Y, smallCherries]
            split_ifs
            · exact le_rfl
            · exact Nat.cast_nonneg _
          refine h2.trans ?_
          unfold cherry
          rw [natCast_card_filter]
          refine sum_le_sum fun e _ => ?_
          by_cases hf : π e.1 ≠ π e.2
          · by_cases hc : (baseGraph u).Adj x (π e.1) ∧ (baseGraph u).Adj x (π e.2)
            · have h3 := hc.1.2
              have h4 := hc.2.2
              simp [hf, hc, bit, h3, h4]
            · have : ¬ (π e.1 ≠ π e.2 ∧ (baseGraph u).Adj x (π e.1) ∧
                  (baseGraph u).Adj x (π e.2)) := fun h => hc h.2
              rw [ite_eq_right this, ite_eq_left hf]
              exact mul_nonneg (bit_nonneg _) (bit_nonneg _)
          · have : ¬ (π e.1 ≠ π e.2 ∧ (baseGraph u).Adj x (π e.1) ∧
                (baseGraph u).Adj x (π e.2)) := fun h => hf h.1
            rw [ite_eq_right this, ite_eq_right hf]
        refine ((edgeLaw m p hp).ev_mono hdom).trans ?_
        rw [Law.ev_sum]
        have h3 : ∀ e ∈ pairsLt J, (edgeLaw m p hp).ev (fun u =>
            if π e.1 ≠ π e.2 then bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0) ≤
              p ^ 2 := by
          intro e _
          by_cases hf : π e.1 ≠ π e.2
          · have he : (fun u : Coord m → Bool => if π e.1 ≠ π e.2 then
                bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0) =
                fun u => bit (u (key x (π e.1))) * bit (u (key x (π e.2))) := by
              funext u
              rw [ite_eq_left hf]
            rw [he]
            exact (ev_bit_mul hp fun h => hf (key_left_inj.mp h)).le
          · have he : (fun u : Coord m → Bool => if π e.1 ≠ π e.2 then
                bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0) = fun _ => 0 := by
              funext u
              rw [ite_eq_right hf]
            rw [he, Law.ev_const]
            exact sq_nonneg p
        refine (sum_le_sum h3).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)
        have := card_pairsLt_le J
        rwa [hJc] at this
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (Tᶜ : Finset (Fin m)).card ≤ m := (card_le_univ _).trans_eq (by simp)
      exact_mod_cast this
    exact block_tail (fun _ : Coord m => bernoulli p hp) Tᶜ Y S hdep hS (by positivity) hY
      hmean θ.aS
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u =>
    ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s, θ.aS ≤
      ∑ x ∈ (J.image π)ᶜ, smallCherries (baseGraph u) π θ.t₂ J x) fun u h => ?_) ?_
  · simp only [SOK, not_forall, not_lt] at h
    obtain ⟨J, hJ, h⟩ := h
    exact ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJ⟩, h⟩
  · simpa using (edgeLaw m p hp).pr_exists_le_card _ _ hone

end Classical

/-- The sum of the six failure probabilities of the good event for one colour. -/
noncomputable def badBound (θ : Thr) (n m : ℕ) (p : ℝ) : ℝ :=
  m * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) +
  m * Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) +
  (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) +
  m * Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) +
  (n.choose θ.s) * ((m.choose θ.b₀) *
    Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ))) +
  (n.choose θ.s) *
    Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) - θ.aS) / (θ.t₂ ^ 2 / 2))

/-- Lemma 3.1 and the probabilistic part of Lemma 3.2 for one colour. -/
theorem pr_not_good₁ (θ : Thr) (n m : ℕ) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hφ : 0 < θ.φ) (ht₂ : 0 < θ.t₂) :
    (colorLaw n m p hp).pr (fun z => ¬ Good₁ θ (baseGraph z.1) z.2) ≤ badBound θ n m p := by
  classical
  set P := colorLaw n m p hp with hP
  have h1 : P.pr (fun z => ¬ FiberOK θ z.2) ≤
      m * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) := by
    rw [hP, colorLaw, Law.pr_independent_snd (A := fun π => ¬ FiberOK θ π)]
    exact pr_not_fiberOK θ n m
  have h2 : P.pr (fun z => ¬ DegOK θ (baseGraph z.1)) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) := by
    rw [hP, colorLaw, Law.pr_independent_fst (A := fun u => ¬ DegOK θ (baseGraph u))]
    exact pr_not_degOK θ hp
  have h3 : P.pr (fun z => ¬ CodegOK θ (baseGraph z.1)) ≤
      (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) := by
    rw [hP, colorLaw, Law.pr_independent_fst (A := fun u => ¬ CodegOK θ (baseGraph u))]
    exact pr_not_codegOK θ hp
  have h4 : P.pr (fun z => FiberOK θ z.2 ∧ ¬ XOK θ (baseGraph z.1) z.2) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) := by
    refine Law.pr_independent_le_right _ _ fun π => ?_
    by_cases hπ : FiberOK θ π
    · exact le_trans (Law.pr_mono _ fun u h => h.2) (pr_not_XOK θ hp hπ hφ)
    · rw [Law.pr_eq_zero _ fun u h => hπ h.1]
      positivity
  have h5 : P.pr (fun z => FiberOK θ z.2 ∧ ¬ MOK θ (baseGraph z.1) z.2) ≤
      (n.choose θ.s) * ((m.choose θ.b₀) *
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ))) := by
    refine Law.pr_independent_le_right _ _ fun π => ?_
    by_cases hπ : FiberOK θ π
    · exact le_trans (Law.pr_mono _ fun u h => h.2) (pr_not_MOK θ hp hπ hφ)
    · rw [Law.pr_eq_zero _ fun u h => hπ h.1]
      positivity
  have h6 : P.pr (fun z => ¬ SOK θ (baseGraph z.1) z.2) ≤
      (n.choose θ.s) * Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) -
        θ.aS) / (θ.t₂ ^ 2 / 2)) :=
    Law.pr_independent_le_right _ _ fun π => pr_not_SOK θ hp π ht₂
  have hsplit : ∀ z : Color n m, ¬ Good₁ θ (baseGraph z.1) z.2 →
      (((((¬ FiberOK θ z.2 ∨ ¬ DegOK θ (baseGraph z.1)) ∨ ¬ CodegOK θ (baseGraph z.1)) ∨
        (FiberOK θ z.2 ∧ ¬ XOK θ (baseGraph z.1) z.2)) ∨
        (FiberOK θ z.2 ∧ ¬ MOK θ (baseGraph z.1) z.2)) ∨ ¬ SOK θ (baseGraph z.1) z.2) := by
    intro z h
    unfold Good₁ at h
    tauto
  refine (P.pr_mono hsplit).trans ?_
  unfold badBound
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h6)
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h5)
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h4)
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h3)
  exact (P.pr_or_le _ _).trans (add_le_add h1 h2)

end RamseyR3kShort.Construction
