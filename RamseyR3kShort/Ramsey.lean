module

public import RamseyR3kShort.Defs
import Mathlib.Tactic

@[expose] public section

/-!
# Independence number and forcing orders

The independence number of `Defs.lean` agrees with Mathlib's, every size up to it is
realized, degrees in a triangle-free graph are bounded by it, and the property of forcing
a triangle or a large independent set is monotone in the order.
-/

namespace RamseyR3kShort

open Finset

/-- The finite supremum agrees with Mathlib's graph independence number. -/
theorem indepNum_eq {V : Type*} [Fintype V] (G : SimpleGraph V) : indepNum G = G.indepNum := by
  unfold indepNum SimpleGraph.indepNum
  congr 1
  ext k
  simp [HasIndepSetOfSize, SimpleGraph.isNIndepSet_iff, and_comm]

/-- All cardinalities up to the independence number are realized. -/
theorem hasIndep_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    HasIndepSetOfSize G k ↔ k ≤ indepNum G := by
  rw [indepNum_eq]
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact ht.card_le_indepNum
  · intro hk
    obtain ⟨t, ht⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨u, hut, hu⟩ := exists_subset_card_eq (hk.trans ht.card_eq.ge)
    exact ⟨u, hu, ht.isIndepSet.mono hut⟩

/-- Each vertex degree in a triangle-free graph is bounded by the independence number. -/
theorem degree_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : IsTriangleFree G) (v : V) : G.degree v ≤ indepNum G := by
  apply (hasIndep_iff G _).mp
  exact ⟨G.neighborFinset v, rfl, by simpa using G.isIndepSet_neighborSet_of_triangleFree hg v⟩

/-- A witness at a smaller order forces an independent set in each larger triangle-free graph. -/
theorem forcing_mono {m n k : ℕ} (hmn : m ≤ n)
    (hm : ∀ G : SimpleGraph (Fin m), ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k)
    (G : SimpleGraph (Fin n)) (hg : IsTriangleFree G) : HasIndepSetOfSize G k := by
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let H := G.comap e
  have he : IsTriangleFree H :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap e G).isContained hg
  obtain ⟨s, hs, his⟩ := (hm H).resolve_left (not_not_intro he)
  refine ⟨s.map e, by simpa using hs, ?_⟩
  intro x hx y hy hxy
  obtain ⟨x, hxs, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y, hys, rfl⟩ := Finset.mem_map.mp hy
  exact his hxs hys (fun h => hxy (congrArg e h))

end RamseyR3kShort
