module

public import RamseyR3kShort.Defs
import Mathlib.Tactic

@[expose] public section

/-!
# The two-coloured blow-up and its deletion rules (Section 2)

Given two base graphs and two projections of the vertex set, an edge of one colour
survives when it lies in no monochromatic triangle whose smallest base vertex is opposite
to it and in no triangle whose other two edges have the other colour. The graph of
surviving edges is always triangle-free.
-/

namespace RamseyR3kShort

/-! ## Two-color blow-ups and the deletion rules of Section 2 -/

namespace Construction

variable {V A B : Type*} [LinearOrder A] [LinearOrder B]

/-- A red edge that survives both triangle deletion rules. The two conditions run over
actual vertices, so a vertex of the base graph with empty fiber causes no deletion. -/
def Survives (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B)
    (v w : V) : Prop :=
  R.Adj (r v) (r w) ∧
    (∀ z, r z < r v → r z < r w → R.Adj (r z) (r v) → ¬ R.Adj (r z) (r w)) ∧
    (∀ z, B₀.Adj (b z) (b v) → ¬ B₀.Adj (b z) (b w))

omit [LinearOrder B] in
theorem survives_symm {R : SimpleGraph A} {B₀ : SimpleGraph B} {r : V → A} {b : V → B}
    {v w : V} (h : Survives R B₀ r b v w) : Survives R B₀ r b w v :=
  ⟨h.1.symm, fun z hz₁ hz₂ h₁ h₂ => h.2.1 z hz₂ hz₁ h₂ h₁,
    fun z h₁ h₂ => h.2.2 z h₂ h₁⟩

/-- The simple graph underlying the surviving red and blue edges. -/
def graph (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B) : SimpleGraph V where
  Adj v w := Survives R B₀ r b v w ∨ Survives B₀ R b r v w
  symm := ⟨fun _ _ => Or.imp survives_symm survives_symm⟩
  loopless := ⟨fun _ h => h.elim (fun a => R.loopless.irrefl _ a.1)
    (fun a => B₀.loopless.irrefl _ a.1)⟩

omit [LinearOrder B] in
private theorem no_mono {R : SimpleGraph A} {B₀ : SimpleGraph B} {r : V → A} {b : V → B}
    {x y z : V} (hxy : Survives R B₀ r b x y) (hxz : Survives R B₀ r b x z)
    (hyz : Survives R B₀ r b y z) : False := by
  rcases lt_or_gt_of_ne hxy.1.ne with h | h
  · rcases lt_or_gt_of_ne hxz.1.ne with h' | h'
    · exact hyz.2.1 x h h' hxy.1 hxz.1
    · exact hxy.2.1 z h' (h'.trans h) hxz.1.symm hyz.1.symm
  · rcases lt_or_gt_of_ne hyz.1.ne with h' | h'
    · exact hxz.2.1 y h h' hxy.1.symm hyz.1
    · exact hxy.2.1 z (h'.trans h) h' hxz.1.symm hyz.1.symm

/-- Every pair of input graphs and projections yields a triangle-free graph. -/
theorem triangle_free (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B) :
    IsTriangleFree (graph R B₀ r b) := by
  classical
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  rcases hxy with hr | hb <;> rcases hxz with hr' | hb' <;> rcases hyz with hr'' | hb''
  · exact no_mono hr hr' hr''
  · exact hb''.2.2 x hr.1 hr'.1
  · exact hb'.2.2 y hr.1.symm hr''.1
  · exact hr.2.2 z hb'.1.symm hb''.1.symm
  · exact hb.2.2 z hr'.1.symm hr''.1.symm
  · exact hr'.2.2 y hb.1.symm hb''.1
  · exact hr''.2.2 x hb.1 hb'.1
  · exact no_mono hb hb' hb''

/-- For a pair in an independent set, a still eligible red base pair must be absent. -/
theorem absent_of_unblocked {R : SimpleGraph A} {B₀ : SimpleGraph B} {r : V → A} {b : V → B}
    {I : Set V} (hI : (graph R B₀ r b).IsIndepSet I) {v w : V}
    (hv : v ∈ I) (hw : w ∈ I) (hvw : v ≠ w)
    (hr : ∀ z, r z < r v → r z < r w → R.Adj (r z) (r v) → ¬ R.Adj (r z) (r w))
    (hb : ∀ z, B₀.Adj (b z) (b v) → ¬ B₀.Adj (b z) (b w)) : ¬ R.Adj (r v) (r w) :=
  fun he => hI hv hw hvw (Or.inl ⟨he, hr, hb⟩)

/-- The construction is symmetric in the two colours. -/
theorem graph_comm (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B) :
    graph R B₀ r b = graph B₀ R b r :=
  SimpleGraph.ext (funext fun _ => funext fun _ => propext or_comm)

end Construction
end RamseyR3kShort
