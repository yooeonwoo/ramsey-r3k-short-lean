module

public import RamseyR3kShort.ShearerLocal
import Mathlib.Tactic

@[expose] public section

/-!
# Shearer's independence bound (Theorem 5.1)

Averaging the local changes over all choices of the removed vertex shows that some vertex
pays for its own removal, and induction on the vertex set gives an independent set whose
size is at least the total weight.
-/

namespace RamseyR3kShort

open Finset

namespace Shearer

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

omit [DecidableEq V] in
/-- Swap the ends of each oriented edge in an induced subgraph. -/
theorem swap (s : Finset V) (f : V → V → ℝ) :
    (∑ k ∈ s, ∑ j ∈ nb G s k, f k j) = ∑ k ∈ s, ∑ j ∈ nb G s k, f j k := by
  simp only [nb, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j k]

/-- Total change at one vertex, as the chosen center ranges over the whole graph. -/
theorem sum_change (s : Finset V) (k : V) (hk : k ∈ s) :
    (∑ x ∈ s, change G s x k) =
      -((deg G s k : ℝ) + 1) * shearerF (deg G s k) -
      (deg G s k : ℝ) * drop G s k +
      ∑ j ∈ nb G s k, (deg G s j : ℝ) * drop G s k := by
  simp only [change, sum_add_distrib]
  rw [sum_comm (s := s) (t := nb G s k)]
  simp only [sum_ite_eq', hk, ite_true]
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  simp [deg, nb]
  ring

omit [DecidableEq V] in
/-- Pairing two orientations favors the higher degree times the larger marginal gain. -/
theorem pair_ineq (s : Finset V) {k j : V} (hk : k ∈ s) (hj : j ∈ nb G s k) :
    (deg G s k : ℝ) * drop G s k + (deg G s j : ℝ) * drop G s j ≤
      (deg G s j : ℝ) * drop G s k + (deg G s k : ℝ) * drop G s j := by
  have hkpos : 0 < deg G s k := card_pos.mpr ⟨j, hj⟩
  have hjpos : 0 < deg G s j :=
    card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, (mem_filter.mp hj).2.symm⟩⟩
  have hd {u v : V} (hu : 0 < deg G s u) (hv : 0 < deg G s v) (hle : deg G s u ≤ deg G s v) :
      drop G s v ≤ drop G s u := by
    have h := shearerF_drop_antitone (Nat.sub_le_sub_right hle 1)
    simpa [drop, Nat.sub_add_cancel hu, Nat.sub_add_cancel hv] using h
  rcases le_total (deg G s k) (deg G s j) with h | h
  · have he : (deg G s k : ℝ) ≤ deg G s j := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hd hkpos hjpos h))]
  · have he : (deg G s j : ℝ) ≤ deg G s k := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hd hjpos hkpos h))]

omit [DecidableEq V] in
theorem marginal_sum (s : Finset V) :
    (∑ k ∈ s, (deg G s k : ℝ)^2 * drop G s k) ≤
      ∑ k ∈ s, ∑ j ∈ nb G s k, (deg G s j : ℝ) * drop G s k := by
  have h := sum_le_sum (s := s) (fun k hk =>
    sum_le_sum (s := nb G s k) (fun j hj => pair_ineq G s hk hj))
  simp only [sum_add_distrib] at h
  rw [swap G s (fun _ j => (deg G s j : ℝ) * drop G s j),
      swap G s (fun k j => (deg G s k : ℝ) * drop G s j)] at h
  simp only [sum_const, nsmul_eq_mul] at h
  have hh : (∑ k ∈ s, (deg G s k : ℝ)^2 * drop G s k) =
      ∑ k ∈ s, ((nb G s k).card : ℝ) * ((deg G s k : ℝ) * drop G s k) := by
    apply sum_congr rfl
    intro k _
    unfold deg
    ring
  rw [hh]
  linarith

theorem weight_identity (d : ℕ) :
    1 - ((d : ℝ)+1) * shearerF d - d * (shearerF (d-1) - shearerF d) +
      (d : ℝ)^2 * (shearerF (d-1) - shearerF d) = 0 := by
  cases d with
  | zero => norm_num [shearerF]
  | succ d =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    linarith only [shearerF_step d]

/-- A center whose selection pays for its entire loss in potential. -/
theorem exists_center (s : Finset V) (hs : s.Nonempty) :
    ∃ x ∈ s, 0 ≤ 1 + ∑ k ∈ s, change G s x k := by
  by_contra! h
  have hneg := sum_neg (s := s) h hs
  rw [sum_add_distrib, sum_comm (f := fun x k => change G s x k)] at hneg
  have hh : (∑ k ∈ s, ∑ x ∈ s, change G s x k) =
      ∑ k ∈ s, (-((deg G s k : ℝ) + 1) * shearerF (deg G s k) -
      (deg G s k : ℝ) * drop G s k +
      ∑ j ∈ nb G s k, (deg G s j : ℝ) * drop G s k) :=
    sum_congr rfl (sum_change G s)
  rw [hh, sum_add_distrib] at hneg
  have hzero : (∑ k ∈ s, (1 + (-((deg G s k : ℝ) + 1) * shearerF (deg G s k) -
      (deg G s k : ℝ) * drop G s k) + (deg G s k : ℝ)^2 * drop G s k)) = 0 := by
    apply sum_eq_zero
    intro k _
    unfold drop
    linarith only [weight_identity (deg G s k)]
  simp only [sum_add_distrib] at hzero
  linarith [marginal_sum G s]

/-- An independent subset of any induced subgraph realizes at least its potential. -/
theorem subset_bound (hg : IsTriangleFree G) (s : Finset V) :
    ∃ t ⊆ s, G.IsIndepSet (t : Set V) ∧ ∑ k ∈ s, shearerF (deg G s k) ≤ (t.card : ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp [SimpleGraph.IsIndepSet], by simp⟩
    obtain ⟨x, hx, hc⟩ := exists_center G s hs
    have hsub : rest G s x ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
      intro e
      have : x ∈ rest G s x := e.symm ▸ hx
      simp [rest] at this
    obtain ⟨t, ht, hI, hw⟩ := ih (rest G s x) hsub
    have hxt : x ∉ t := fun h => (mem_filter.mp (ht h)).2.1 rfl
    refine ⟨insert x t, insert_subset hx (ht.trans hsub.subset), ?_, ?_⟩
    · rw [coe_insert]
      apply Set.Pairwise.insert hI
      intro y hy _
      have hxy := (mem_filter.mp (ht hy)).2.2
      exact ⟨hxy, fun h => hxy h.symm⟩
    · rw [card_insert_of_notMem hxt, Nat.cast_add, Nat.cast_one]
      linarith [changes_le G hg s x]

end Shearer

/-- Shearer's independence estimate on the full vertex set. -/
theorem shearer_bound_proved {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : IsTriangleFree G) : ∑ v : V, shearerF (G.degree v) ≤ (indepNum G : ℝ) := by
  classical
  obtain ⟨t, _, hI, ht⟩ := Shearer.subset_bound G hg univ
  have he : ∀ v, Shearer.deg G univ v = G.degree v := fun v => by
    rw [Shearer.deg, Shearer.nb, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  simp_rw [he] at ht
  apply ht.trans
  exact_mod_cast (le_csSup (show BddAbove {k | HasIndepSetOfSize G k} from
    ⟨Fintype.card V, fun _ ⟨T, e, _⟩ => e ▸ T.card_le_univ⟩)
    (show t.card ∈ {k | HasIndepSetOfSize G k} from ⟨t, rfl, hI⟩))

end RamseyR3kShort
