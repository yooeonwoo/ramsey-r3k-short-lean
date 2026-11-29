module

public import RamseyR3kShort.Numerics
public import RamseyR3kShort.Ramsey
import Mathlib.Tactic

@[expose] public section

/-!
# The final union bound (proof of Theorem 1.3)

The bad event of the random construction is that the good event fails, or that some
vertex set of the representative size is independent while one of the two projections is
injective on it. Its probability is below one, so some outcome avoids it. For such an
outcome every `K`-set contains, by Lemma 4.1, a representative set on which a projection
is injective, and that set is not independent.
-/

namespace RamseyR3kShort.Construction

open Finset FiniteProbability

variable {n m : ℕ}

/-- Lemma 4.1 for the sample space of the construction. -/
theorem pr_not_projOK (θ : Thr) (K : ℕ) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hs : θ.s - 1 ≤ m) :
    (sampleLaw n m p hp).pr (fun z => ¬ ProjOK θ K z.1.2 z.2.2) ≤
      (n.choose K : ℝ) * ((m.choose (θ.s - 1) : ℝ) * (((θ.s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 := by
  have h1 := Law.pr_independent_snd_snd (edgeLaw m p hp) (mapLaw n m) (edgeLaw m p hp)
    (mapLaw n m) (fun q : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ProjOK θ K q.1 q.2)
  have h2 := Projection.small_both_pr (V := Fin n) (A := Fin m) K (θ.s - 1) (by simpa using hs)
  simp only [Fintype.card_fin] at h2
  refine (le_of_eq h1).trans (le_trans (Law.pr_mono _ fun q h => ?_) h2)
  simp only [ProjOK, not_forall, not_or, not_le] at h
  obtain ⟨I, hI, h3, h4⟩ := h
  exact ⟨I, hI, by omega, by omega⟩

/-- If the failure probabilities add up to less than one, some outcome of the construction
is a triangle-free graph without independent sets of size `K`. -/
theorem exists_graph_of_bound (θ : Thr) (hv : θ.Valid m) [NeZero m] {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hp1 : p < 1) (hφ : 0 < θ.φ) (ht₂ : 0 < θ.t₂) (K : ℕ)
    (hs : θ.s - 1 ≤ m)
    (hsum : 2 * badBound θ n m p +
        (n.choose K : ℝ) * ((m.choose (θ.s - 1) : ℝ) * (((θ.s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 +
        (n.choose θ.s : ℝ) * (2 * (1 - p) ^ θ.forced) < 1) :
    ∃ G : SimpleGraph (Fin n), IsTriangleFree G ∧ ¬ HasIndepSetOfSize G K := by
  classical
  set P := sampleLaw n m p hp with hP
  have hgood : P.pr (fun z => ¬ Good θ K z) ≤ 2 * badBound θ n m p +
      (n.choose K : ℝ) * ((m.choose (θ.s - 1) : ℝ) * (((θ.s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 := by
    have h1 : P.pr (fun z => ¬ Good₁ θ (baseGraph z.1.1) z.1.2) ≤ badBound θ n m p := by
      rw [hP, sampleLaw, Law.pr_independent_fst
        (A := fun c : Color n m => ¬ Good₁ θ (baseGraph c.1) c.2)]
      exact pr_not_good₁ θ n m hp hφ ht₂
    have h2 : P.pr (fun z => ¬ Good₁ θ (baseGraph z.2.1) z.2.2) ≤ badBound θ n m p := by
      rw [hP, sampleLaw, Law.pr_independent_snd
        (A := fun c : Color n m => ¬ Good₁ θ (baseGraph c.1) c.2)]
      exact pr_not_good₁ θ n m hp hφ ht₂
    have h3 := pr_not_projOK (n := n) θ K hp hs
    have hsplit : ∀ z : Sample n m, ¬ Good θ K z →
        ((¬ Good₁ θ (baseGraph z.1.1) z.1.2 ∨ ¬ Good₁ θ (baseGraph z.2.1) z.2.2) ∨
          ¬ ProjOK θ K z.1.2 z.2.2) := by
      intro z h
      unfold Good at h
      tauto
    refine (P.pr_mono hsplit).trans ?_
    refine (P.pr_or_le _ _).trans ?_
    have h4 := P.pr_or_le (fun z => ¬ Good₁ θ (baseGraph z.1.1) z.1.2)
      (fun z => ¬ Good₁ θ (baseGraph z.2.1) z.2.2)
    linarith
  have hsets : P.pr (fun z => ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      (Set.InjOn z.1.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
          Good θ K z) ∨
        (Set.InjOn z.2.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
          Good θ K z)) ≤ (n.choose θ.s : ℝ) * (2 * (1 - p) ^ θ.forced) := by
    refine (P.pr_exists_le_card _ _ (c := 2 * (1 - p) ^ θ.forced) fun J hJ => ?_).trans ?_
    · have hJc := (mem_powersetCard.mp hJ).2
      refine (P.pr_or_le _ _).trans ?_
      have h1 := pr_red_event θ hv hp hp1 K J hJc
      have h2 := pr_blue_event θ hv hp hp1 K J hJc
      linarith
    · simp
  have hbad : P.pr (fun z => ¬ Good θ K z ∨
      ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
        (Set.InjOn z.1.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
            Good θ K z) ∨
          (Set.InjOn z.2.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
            Good θ K z)) < 1 :=
    lt_of_le_of_lt ((P.pr_or_le _ _).trans (add_le_add hgood hsets)) hsum
  obtain ⟨z, hz⟩ := P.exists_not_of_pr_lt_one hbad
  have hG : Good θ K z := by
    by_contra hc
    exact hz (Or.inl hc)
  refine ⟨realization z, realization_free z, ?_⟩
  rintro ⟨I, hI, hind⟩
  rcases hG.2.2 I hI with hr | hb
  · obtain ⟨J, hJI, hJc, hinj⟩ := Projection.exists_injOn_subset I z.1.2 hr
    exact hz (Or.inr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJc⟩,
      Or.inl ⟨hinj, hind.mono (coe_subset.mpr hJI), hG⟩⟩)
  · obtain ⟨J, hJI, hJc, hinj⟩ := Projection.exists_injOn_subset I z.2.2 hb
    exact hz (Or.inr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJc⟩,
      Or.inr ⟨hinj, hind.mono (coe_subset.mpr hJI), hG⟩⟩)

/-- At every large order the construction produces a triangle-free graph without
independent sets of the cutoff size. -/
theorem exists_graph_of_large {n : ℕ} (h : Large n) :
    ∃ G : SimpleGraph (Fin n), IsTriangleFree G ∧ ¬ HasIndepSetOfSize G (cutoff n) := by
  have hb := basic_of_large h
  have : NeZero (baseSize n) := ⟨Nat.succ_ne_zero _⟩
  have hL0 := hb.L_pos
  refine exists_graph_of_bound (paperThr n) hb.valid hb.p_mem hb.p_lt_one ?_ ?_ (cutoff n)
    hb.s_sub_one_le ?_
  · change (0 : ℝ) < 3 * Real.log n ^ 2
    positivity
  · change (0 : ℝ) < Real.log n ^ 4
    positivity
  · have h1 := hb.badBound_le
    have h2 := hb.proj_term
    have h3 := hb.expo_term
    have h4 := hb.exp_neg_L_lt
    change 2 * badBound (paperThr n) n (baseSize n) (density n) +
      (n.choose (cutoff n) : ℝ) * (((baseSize n).choose (repSize n - 1) : ℝ) *
        (((repSize n - 1 : ℕ) : ℝ) / baseSize n) ^ cutoff n) ^ 2 +
      (n.choose (repSize n) : ℝ) * (2 * (1 - density n) ^ (paperThr n).forced) < 1
    have h1' : badBound (paperThr n) n (baseSize n) (density n) ≤ 6 * Real.exp (-Real.log n) :=
      h1
    have h3' : (n.choose (repSize n) : ℝ) * (2 * (1 - density n) ^ (paperThr n).forced) ≤
        Real.exp (-Real.log n) := h3
    linarith

/-- Theorem 1.3. For every large `n` there is a triangle-free graph on `n` vertices whose
independence number is at most `(10 + ε) √(n log n)`. -/
theorem small_indep_proved :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), IsTriangleFree G ∧
        (indepNum G : ℝ) ≤ (10 + ε) * Real.sqrt ((n : ℝ) * Real.log n) := by
  intro ε hε
  filter_upwards [eventually_large] with n hn
  obtain ⟨G, hg, hbad⟩ := exists_graph_of_large hn
  set a := Real.sqrt ((n : ℝ) * Real.log n) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hα : indepNum G ≤ ⌊10 * a⌋₊ := by
    rw [hasIndep_iff] at hbad
    change ¬ ⌊10 * a⌋₊ + 1 ≤ indepNum G at hbad
    omega
  refine ⟨G, hg, ?_⟩
  calc
    (indepNum G : ℝ) ≤ (⌊10 * a⌋₊ : ℝ) := by exact_mod_cast hα
    _ ≤ 10 * a := Nat.floor_le (by positivity)
    _ ≤ (10 + ε) * a := by nlinarith [mul_nonneg hε.le ha0]

end RamseyR3kShort.Construction
