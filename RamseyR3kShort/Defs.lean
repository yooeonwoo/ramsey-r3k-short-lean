module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Definitions

The definitions shared with `Challenge.lean`: triangle-free graphs, independent sets of a
given size, the independence number, the Ramsey number $R(3,k)$ and Shearer's function.
-/

namespace RamseyR3kShort

/-- The graph contains no clique on three vertices. -/
def IsTriangleFree {V : Type*} (G : SimpleGraph V) : Prop := G.CliqueFree 3

/-- Some independent vertex set has exactly `k` elements. -/
def HasIndepSetOfSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ G.IsIndepSet (S : Set V)

/-- The independence number $\alpha(G)$: the maximum cardinality of an independent set in a
finite graph. -/
noncomputable def indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | HasIndepSetOfSize G k}

/-- The Ramsey number $R(3,k)$: the least order forcing a triangle or an independent set of
size `k`. -/
noncomputable def ramsey3 (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ G : SimpleGraph (Fin N), ¬ IsTriangleFree G ∨ HasIndepSetOfSize G k}

/-- Shearer's degree weight: $f(0) = 1$ and $f(d) = (1 + (d^2 - d) f(d-1)) / (d^2 + 1)$. -/
noncomputable def shearerF : ℕ → ℝ
  | 0 => 1
  | d + 1 => (1 + (((d : ℝ) + 1) ^ 2 - (d + 1)) * shearerF d) / (((d : ℝ) + 1) ^ 2 + 1)

end RamseyR3kShort
