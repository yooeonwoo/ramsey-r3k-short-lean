module

public import RamseyR3kShort.Deletions
public import RamseyR3kShort.RandomGraph
import Mathlib.Tactic

@[expose] public section

/-!
# The good event for one colour

One colour of the construction is a base graph `H` on `Fin m` with a projection
`π : Fin n → Fin m`. The good event collects the high-probability properties used in
Section 3: small fibres, bounded base degrees and codegrees, bounded blown-up
neighbourhoods, and the two uniform estimates over all vertex sets of a fixed size that
control the medium and the small classes of Lemma 3.2. On the good event the number of
closed pairs inside any vertex set of that size is bounded deterministically.
-/

namespace RamseyR3kShort.Construction

open Finset Deletions

/-- Numerical thresholds of the good event. -/
structure Thr where
  /-- Size of the vertex sets over which the union bounds run. -/
  s : ℕ
  /-- Number of base vertices in the medium-class union bound. -/
  b₀ : ℕ
  /-- Bound on the fibre sizes. -/
  φ : ℝ
  /-- Bound on the base degrees. -/
  Db : ℝ
  /-- Bound on the base codegrees. -/
  β₀ : ℝ
  /-- Bound on the blown-up neighbourhoods. -/
  D : ℝ
  /-- Threshold between the medium and the large class. -/
  t₁ : ℝ
  /-- Threshold between the small and the medium class. -/
  t₂ : ℝ
  /-- Bound on the total over the medium and large classes. -/
  Y₀ : ℝ
  /-- Bound on the truncated cherry count of the small class. -/
  aS : ℝ

/-- The side conditions on the thresholds used by the deterministic estimates. -/
structure Thr.Valid (θ : Thr) (m : ℕ) : Prop where
  ht₁ : 0 < θ.t₁
  ht₂ : 0 ≤ θ.t₂
  ht : θ.t₂ ≤ θ.t₁
  hb₀ : θ.b₀ ≤ m
  hY : θ.Y₀ ≤ θ.b₀ * θ.t₂
  hφ : 0 ≤ θ.φ
  hβ₀ : 0 ≤ θ.β₀
  hD : 0 ≤ θ.D
  hDb : 0 ≤ θ.Db

/-- The bound on the number of cherries when at most `Dj` vertices of the set lie over
any neighbourhood. -/
noncomputable def Thr.cherryCap (θ : Thr) (Dj : ℝ) : ℝ :=
  Dj / 2 * (θ.s + (θ.Y₀ / θ.t₁) ^ 2 * (θ.β₀ * θ.φ) / 2) + θ.t₁ * θ.Y₀ / 2 +
    θ.s * θ.t₂ ^ 2 / 2 + θ.aS

variable {n m : ℕ}

/-- Every fibre of the projection has at most `φ` vertices. -/
def FiberOK (θ : Thr) (π : Fin n → Fin m) : Prop :=
  ∀ a : Fin m, ((univ.filter (fun v => π v = a)).card : ℝ) ≤ θ.φ

section Classical

open scoped Classical

/-- Every base vertex has degree at most `Db`. -/
def DegOK (θ : Thr) (H : SimpleGraph (Fin m)) : Prop :=
  ∀ x, ((univ.filter (fun z => H.Adj x z)).card : ℝ) ≤ θ.Db

/-- Two distinct base vertices have at most `β₀` common neighbours. -/
def CodegOK (θ : Thr) (H : SimpleGraph (Fin m)) : Prop :=
  ∀ x y, x ≠ y → ((univ.filter (fun z => H.Adj x z ∧ H.Adj y z)).card : ℝ) ≤ θ.β₀

/-- Every blown-up neighbourhood has at most `D` vertices. -/
def XOK (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  ∀ x, ((univ.filter (fun v => H.Adj x (π v))).card : ℝ) ≤ θ.D

/-- For every `s`-set `J`, any `b₀` base vertices see fewer than `Y₀` vertices of `J` in
total. -/
def MOK (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  ∀ (J : Finset (Fin n)) (B : Finset (Fin m)), J.card = θ.s → B.card = θ.b₀ →
    (∑ x ∈ B, (dcount H π J x : ℝ)) < θ.Y₀

/-- For every `s`-set `J`, the truncated cherry counts over the base vertices outside the
projection of `J` total less than `aS`. -/
def SOK (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  ∀ J : Finset (Fin n), J.card = θ.s →
    (∑ x ∈ (J.image π)ᶜ, smallCherries H π θ.t₂ J x) < θ.aS

/-- The good event for one colour. -/
def Good₁ (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  FiberOK θ π ∧ DegOK θ H ∧ CodegOK θ H ∧ XOK θ H π ∧ MOK θ H π ∧ SOK θ H π

variable {θ : Thr} {H : SimpleGraph (Fin m)} {π : Fin n → Fin m}

/-- On the good event, the cherries of an `s`-set are bounded in terms of a cap for the
number of its vertices over a single neighbourhood. -/
theorem sum_cherry_le_of_good (hv : θ.Valid m) (hG : Good₁ θ H π) {J : Finset (Fin n)}
    (hJ : J.card = θ.s) {Dj : ℝ} (hDj0 : 0 ≤ Dj) (hDj : ∀ x, (dcount H π J x : ℝ) ≤ Dj) :
    (∑ x, ((cherry H π J x).card : ℝ)) ≤ θ.cherryCap Dj := by
  obtain ⟨hF, -, hC, -, hM, hS⟩ := hG
  have := sum_cherry_le H π (J := J) (b₀ := θ.b₀) (t₁ := θ.t₁) (t₂ := θ.t₂) (Y₀ := θ.Y₀)
    (β := θ.β₀ * θ.φ) (aS := θ.aS) (Dj := Dj) hv.ht₁ hv.ht₂ hv.ht hv.hb₀ hv.hY
    (mul_nonneg hv.hβ₀ hv.hφ) hDj0 (fun B hB => hM J B hJ hB) (hS J hJ).le
    (fun x y hxy => inter_card_le H π hv.hφ hF (hC x y hxy) J) hDj
  simpa [Thr.cherryCap, hJ] using this

/-- On the good event, an `s`-set has few closed pairs. -/
theorem closedPairs_le_of_good (hv : θ.Valid m) (hG : Good₁ θ H π) {J : Finset (Fin n)}
    (hJ : J.card = θ.s) :
    ((closedPairs H π J).card : ℝ) ≤ θ.φ * θ.s / 2 + θ.cherryCap θ.D := by
  have h1 := closedPairs_card_le H π J
  have h2 := fiberPairs_card_le π hG.1 J
  have h3 := sum_cherry_le_of_good hv hG hJ hv.hD fun x =>
    le_trans (by exact_mod_cast dcount_le_card_filter H π J x) (hG.2.2.2.1 x)
  rw [hJ] at h2
  linarith

/-- On the good event, an `s`-set on which the projection is injective has very few closed
pairs: the cap is the base degree. -/
theorem closedPairs_le_of_good_injOn (hv : θ.Valid m) (hG : Good₁ θ H π)
    {J : Finset (Fin n)} (hJ : J.card = θ.s) (hinj : Set.InjOn π (J : Set (Fin n))) :
    ((closedPairs H π J).card : ℝ) ≤ θ.cherryCap θ.Db := by
  have h1 := closedPairs_card_le H π J
  have h3 := sum_cherry_le_of_good hv hG hJ hv.hDb fun x =>
    le_trans (by exact_mod_cast dcount_le_of_injOn H π hinj x) (hG.2.1 x)
  rw [fiberPairs_eq_empty hinj] at h1
  simp only [card_empty, Nat.cast_zero, zero_add] at h1
  linarith

/-- The number of vertices of `J` over the neighbourhood of `x`, as a weighted count of
the neighbours of `x`. -/
theorem dcount_eq_sum (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) (J : Finset (Fin n))
    (x : Fin m) :
    (dcount H π J x : ℝ) =
      ∑ z, if H.Adj x z then ((J.filter (fun v => π v = z)).card : ℝ) else 0 := by
  have h1 : dcount H π J x =
      ∑ z, ((J.filter (fun v => H.Adj x (π v))).filter (fun v => π v = z)).card :=
    card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)
  rw [h1, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : H.Adj x z
  · rw [ite_eq_left hz, filter_filter]
    congr 2
    refine filter_congr fun v _ => ?_
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h ▸ hz, h⟩
  · rw [ite_eq_right hz, filter_filter]
    have : J.filter (fun v => H.Adj x (π v) ∧ π v = z) = ∅ :=
      filter_eq_empty_iff.mpr fun v _ h => hz (h.2 ▸ h.1)
    simp [this]

end Classical

end RamseyR3kShort.Construction
