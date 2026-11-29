module

public import RamseyR3kShort.Weights
import Mathlib.Tactic

@[expose] public section

/-!
# Local change of Shearer's potential

Removing a vertex of a triangle-free graph together with its neighbourhood changes the
total weight of the remaining induced subgraph. This file bounds that change vertex by
vertex, working with degrees inside an arbitrary vertex set.
-/

namespace RamseyR3kShort

open Finset

namespace Shearer

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Neighbors in the current vertex set. -/
def nb (s : Finset V) (x : V) := s.filter (G.Adj x)

/-- Vertices left after selecting `x` for an independent set. -/
def rest (s : Finset V) (x : V) := s.filter (fun k => k ≠ x ∧ ¬ G.Adj x k)

/-- Degree within the current induced subgraph. -/
def deg (s : Finset V) (k : V) := (nb G s k).card

/-- Marginal increase in weight when a vertex loses one neighbor. -/
noncomputable def drop (s : Finset V) (k : V) :=
  shearerF (deg G s k - 1) - shearerF (deg G s k)

/-- A lower bound on the weight change at `k` when selecting vertex `x`. -/
noncomputable def change (s : Finset V) (x k : V) : ℝ :=
  (if G.Adj k x then -shearerF (deg G s k) else 0) +
  (if x = k then -shearerF (deg G s k) - (deg G s k : ℝ) * drop G s k else 0) +
  ∑ j ∈ nb G s k, if G.Adj j x then drop G s k else 0

/-- On a surviving vertex the lost neighbors are precisely the neighbors adjacent to `x`. -/
theorem lost_neighbors (s : Finset V) (x k : V) (hxk : ¬ G.Adj x k) :
    deg G (rest G s x) k + ((nb G s k).filter (fun j => G.Adj j x)).card = deg G s k := by
  have he : nb G (rest G s x) k = (nb G s k).filter (fun j => ¬ G.Adj j x) := by
    ext j
    simp only [nb, rest, mem_filter]
    constructor
    · rintro ⟨⟨hj, _, h⟩, hk⟩
      exact ⟨⟨hj, hk⟩, fun e => h e.symm⟩
    · rintro ⟨⟨hj, hk⟩, h⟩
      exact ⟨⟨hj, fun e => hxk (e ▸ hk.symm), fun e => h e.symm⟩, hk⟩
  unfold deg
  rw [he, add_comm, card_filter_add_card_filter_not]

/-- Each vertex's contribution is bounded by its actual change in the potential. -/
theorem change_le (hg : IsTriangleFree G) (s : Finset V) (x k : V) (hk : k ∈ s) :
    change G s x k ≤
      (if k ∈ rest G s x then shearerF (deg G (rest G s x) k) else 0) -
      shearerF (deg G s k) := by
  have hcount : (∑ j ∈ nb G s k, if G.Adj j x then drop G s k else 0) =
      (((nb G s k).filter (fun j => G.Adj j x)).card : ℝ) * drop G s k := by
    rw [← sum_filter]
    simp
  unfold change
  rw [hcount]
  by_cases h : x = k
  · subst x
    have he : (nb G s k).filter (fun j => G.Adj j k) = nb G s k := by
      apply filter_true_of_mem
      exact fun j hj => ((mem_filter.mp hj).2).symm
    simp [he, rest, deg]
  · by_cases ha : G.Adj k x
    · have he : (nb G s k).filter (fun j => G.Adj j x) = ∅ := by
        apply filter_false_of_mem
        intro j hj hjx
        exact hg {k,j,x} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hj).2, ha, hjx⟩)
      simp [ha, h, he, rest, ha.symm]
    · have hxk : ¬ G.Adj x k := fun a => ha a.symm
      have hl := lost_neighbors G s x k hxk
      have hsub : deg G s k - deg G (rest G s x) k =
          ((nb G s k).filter (fun j => G.Adj j x)).card := by omega
      have hgain := shearerF_gain (a := deg G (rest G s x) k) (b := deg G s k) (by omega)
      rw [hsub] at hgain
      simpa [ha, h, rest, hk, Ne.symm h, hxk, drop] using hgain

/-- Summing local changes bounds the induced-subgraph potential after a deletion. -/
theorem changes_le (hg : IsTriangleFree G) (s : Finset V) (x : V) :
    ∑ k ∈ s, change G s x k ≤
      (∑ k ∈ rest G s x, shearerF (deg G (rest G s x) k)) -
      ∑ k ∈ s, shearerF (deg G s k) := by
  have hh := sum_le_sum (fun k hk => change_le G hg s x k hk)
  rw [sum_sub_distrib, ← sum_filter] at hh
  have he : s.filter (· ∈ rest G s x) = rest G s x := by ext; simp [rest]
  rwa [he] at hh

end Shearer
end RamseyR3kShort
