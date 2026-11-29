module

public import RamseyR3kShort.Survival
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

/-!
# Parameters of the construction

For a number `n` of vertices write `L = log n` and `w = √(n L)`. Following Section 2,
the base graphs have `m ≈ n / L²` vertices and edge density `p = √(L / n)`, and
independent sets of size `K ≈ 10 w` are ruled out. All integer roundings are explicit.
The representative sets of the exposure argument have size `s ≈ 4 w`.

The structure `Basic` records the elementary relations between these quantities that
hold for every large `n`; all later numerical estimates are derived from it.
-/

namespace RamseyR3kShort.Construction

open Filter

/-- The rounded threshold at which independent sets must be ruled out. -/
noncomputable def cutoff (n : ℕ) : ℕ := ⌊10 * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ + 1

/-- The rounded order of each base graph, positive even for small inputs. -/
noncomputable def baseSize (n : ℕ) : ℕ := ⌊(n : ℝ) / (Real.log n) ^ 2⌋₊ + 1

/-- Edge probability used in both base graphs. -/
noncomputable def density (n : ℕ) : ℝ := Real.sqrt (Real.log n / n)

/-- The size of the representative sets to which the exposure argument is applied. -/
noncomputable def repSize (n : ℕ) : ℕ := ⌊4 * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ + 1

theorem density_range (n : ℕ) : density n ∈ Set.Icc 0 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  by_cases hn : n = 0
  · simp [density, hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (Real.sqrt_le_iff).mpr
    refine ⟨zero_le_one, ?_⟩
    rw [one_pow]
    exact (div_le_one hn').mpr (Real.log_le_self hn'.le)

/-- The thresholds of the good event as functions of the basic quantities. -/
noncomputable def mkThr (L w p : ℝ) (m s b₀ : ℕ) : Thr where
  s := s
  b₀ := b₀
  φ := 3 * L ^ 2
  Db := 2 * (p * m)
  β₀ := 4 * L
  D := 2 * w
  t₁ := Real.sqrt (w * L ^ 12)
  t₂ := L ^ 4
  Y₀ := 100 * s * L ^ 3
  aS := s * w / 100

/-- The thresholds used at order `n`. -/
noncomputable def paperThr (n : ℕ) : Thr :=
  mkThr (Real.log n) (Real.sqrt ((n : ℝ) * Real.log n)) (density n) (baseSize n) (repSize n)
    ⌈100 * (repSize n : ℝ) / Real.log n⌉₊

/-- The order `n` is large enough for all numerical estimates of the proof. -/
def Large (n : ℕ) : Prop := 2000 ≤ Real.log n ∧ Real.log n ^ 64 ≤ (n : ℝ)

theorem eventually_large : ∀ᶠ n : ℕ in atTop, Large n := by
  have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2000
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 64 ≤ x := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 64)).def one_pos
    filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
    calc Real.log x ^ 64 ≤ ‖Real.log x ^ 64‖ := le_abs_self _
      _ ≤ 1 * ‖id x‖ := hx
      _ = x := by simp [abs_of_nonneg hx0]
  filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually h2] with n hn1 hn2
  exact ⟨hn1, hn2⟩

/-- The elementary relations between the parameters at a large order: `L = log n`,
`w = √(n L)`, `p = √(L / n)`, and the rounded quantities `m`, `s`, `K`, `b₀`. -/
structure Basic (n : ℕ) (L w p : ℝ) (m s K b₀ : ℕ) : Prop where
  hL : 2000 ≤ L
  hlog : Real.log n = L
  hn : 0 < n
  hw2 : w ^ 2 = n * L
  hw0 : 0 < w
  hw : L ^ 30 ≤ w
  hpw : p * w = L
  hpn : p * n = w
  hm1 : (n : ℝ) / L ^ 2 ≤ m
  hm2 : (m : ℝ) ≤ n / L ^ 2 + 1
  hs1 : 4 * w < s
  hs2 : (s : ℝ) ≤ 4 * w + 1
  hK1 : 10 * w < K
  hK2 : (K : ℝ) ≤ 10 * w + 1
  hb1 : 100 * s / L ≤ b₀
  hb2 : (b₀ : ℝ) ≤ 100 * s / L + 1
  hlog4 : Real.log (4 * L ^ 3) ≤ L / 20

theorem basic_of_large {n : ℕ} (h : Large n) :
    Basic n (Real.log n) (Real.sqrt ((n : ℝ) * Real.log n)) (density n) (baseSize n)
      (repSize n) (cutoff n) (paperThr n).b₀ := by
  obtain ⟨hL, hn64⟩ := h
  set L := Real.log n with hLdef
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn64
  have hnL : (0 : ℝ) ≤ n * L := by positivity
  have h60 : (L ^ 30) ^ 2 ≤ n * L := by
    have h1 : L ^ 60 ≤ L ^ 65 := pow_le_pow_right₀ hL1 (by norm_num)
    calc (L ^ 30) ^ 2 = L ^ 60 := by ring
      _ ≤ L ^ 65 := h1
      _ = L ^ 64 * L := by ring
      _ ≤ n * L := mul_le_mul_of_nonneg_right hn64 hL0.le
  have hw0 : 0 < Real.sqrt ((n : ℝ) * L) := Real.sqrt_pos.mpr (by positivity)
  refine
    { hL := hL
      hlog := rfl
      hn := Nat.cast_pos.mp hn0
      hw2 := Real.sq_sqrt hnL
      hw0 := hw0
      hw := ?_
      hpw := ?_
      hpn := ?_
      hm1 := ?_
      hm2 := ?_
      hs1 := ?_
      hs2 := ?_
      hK1 := ?_
      hK2 := ?_
      hb1 := ?_
      hb2 := ?_
      hlog4 := ?_ }
  · calc L ^ 30 = Real.sqrt ((L ^ 30) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n * L) := Real.sqrt_le_sqrt h60
  · rw [density, ← Real.sqrt_mul (div_nonneg hL0.le hn0.le)]
    have : L / n * (n * L) = L * L := by field_simp
    rw [this, Real.sqrt_mul_self hL0.le]
  · calc density n * n = Real.sqrt (L / n) * Real.sqrt ((n : ℝ) ^ 2) := by
          rw [density, Real.sqrt_sq hn0.le]
      _ = Real.sqrt (L / n * (n : ℝ) ^ 2) := (Real.sqrt_mul (div_nonneg hL0.le hn0.le) _).symm
      _ = Real.sqrt (n * L) := by
          congr 1
          field_simp
  · unfold baseSize
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · unfold baseSize
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ n / L ^ 2 by positivity)]
  · unfold repSize
    push_cast
    exact Nat.lt_floor_add_one _
  · unfold repSize
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 4 * Real.sqrt (n * L) by positivity)]
  · unfold cutoff
    push_cast
    exact Nat.lt_floor_add_one _
  · unfold cutoff
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 10 * Real.sqrt (n * L) by positivity)]
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one (by positivity)).le
  · have h4 : (4 * L ^ 3) ^ 20 ≤ (n : ℝ) := by
      have h5 : (4 : ℝ) ^ 20 ≤ L ^ 4 :=
        calc (4 : ℝ) ^ 20 ≤ 2000 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
      calc (4 * L ^ 3) ^ 20 = 4 ^ 20 * L ^ 60 := by ring
        _ ≤ L ^ 4 * L ^ 60 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = L ^ 64 := by ring
        _ ≤ n := hn64
    have h6 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at h6
    push_cast at h6
    linarith

namespace Basic

variable {n : ℕ} {L w p : ℝ} {m s K b₀ : ℕ}

theorem L_pos (h : Basic n L w p m s K b₀) : 0 < L := by linarith [h.hL]

theorem one_le_L (h : Basic n L w p m s K b₀) : 1 ≤ L := by linarith [h.hL]

theorem n_pos (h : Basic n L w p m s K b₀) : (0 : ℝ) < n := Nat.cast_pos.mpr h.hn

theorem exp_L (h : Basic n L w p m s K b₀) : Real.exp L = n := by
  rw [← h.hlog, Real.exp_log h.n_pos]

/-- The quantity `w` dominates every moderate power of `L`. -/
theorem w_ge (h : Basic n L w p m s K b₀) (k : ℕ) (hk : k ≤ 27) :
    (10 : ℝ) ^ 9 * L ^ k ≤ w := by
  have h3 : (10 : ℝ) ^ 9 ≤ L ^ 3 :=
    calc (10 : ℝ) ^ 9 ≤ 2000 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) h.hL 3
  have hk' : L ^ k ≤ L ^ 27 := pow_le_pow_right₀ h.one_le_L hk
  have hLk : (0 : ℝ) ≤ L ^ k := pow_nonneg h.L_pos.le k
  calc (10 : ℝ) ^ 9 * L ^ k ≤ L ^ 3 * L ^ 27 :=
        mul_le_mul h3 hk' hLk (pow_nonneg h.L_pos.le 3)
    _ = L ^ 30 := by ring
    _ ≤ w := h.hw

theorem w_ge_one (h : Basic n L w p m s K b₀) : (10 : ℝ) ^ 9 ≤ w := by
  simpa using h.w_ge 0 (by norm_num)

theorem L_le_w (h : Basic n L w p m s K b₀) : L ≤ w := by
  have := h.w_ge 1 (by norm_num)
  nlinarith [h.L_pos]

theorem p_eq (h : Basic n L w p m s K b₀) : p = L / w := eq_div_of_mul_eq h.hw0.ne' h.hpw

theorem p_pos (h : Basic n L w p m s K b₀) : 0 < p := by
  rw [h.p_eq]
  exact div_pos h.L_pos h.hw0

theorem p_le_one (h : Basic n L w p m s K b₀) : p ≤ 1 := by
  rw [h.p_eq, div_le_one h.hw0]
  exact h.L_le_w

theorem p_lt_one (h : Basic n L w p m s K b₀) : p < 1 := by
  rw [h.p_eq, div_lt_one h.hw0]
  have := h.w_ge 1 (by norm_num)
  nlinarith [h.L_pos]

theorem p_mem (h : Basic n L w p m s K b₀) : p ∈ Set.Icc (0 : ℝ) 1 := ⟨h.p_pos.le, h.p_le_one⟩

theorem w_le_n (h : Basic n L w p m s K b₀) : w ≤ n := by
  have := h.hpn
  nlinarith [h.p_le_one, h.n_pos]

theorem p_sq (h : Basic n L w p m s K b₀) : p ^ 2 * n = L := by
  rw [sq, mul_assoc, h.hpn, h.hpw]

theorem m_pos (h : Basic n L w p m s K b₀) : (0 : ℝ) < m :=
  lt_of_lt_of_le (div_pos h.n_pos (pow_pos h.L_pos 2)) h.hm1

theorem m_le_n (h : Basic n L w p m s K b₀) : (m : ℝ) ≤ n := by
  have h1 : (n : ℝ) / L ^ 2 ≤ n / 4 :=
    div_le_div_of_nonneg_left h.n_pos.le (by norm_num) (by nlinarith [h.hL])
  linarith [h.hm2, h.w_le_n, h.w_ge_one]

theorem sq_L_le_n (h : Basic n L w p m s K b₀) : L * L ≤ n := by
  have := h.w_ge 2 (by norm_num)
  nlinarith [h.w_le_n, h.L_pos]

theorem mp2_le (h : Basic n L w p m s K b₀) : (m : ℝ) * p ^ 2 ≤ 2 / L := by
  have h1 : p ^ 2 * L ≤ 1 := by
    have h2 : p ^ 2 * L * n = L * L := by rw [mul_right_comm, h.p_sq]
    by_contra hc
    have hc' : 1 < p ^ 2 * L := not_le.mp hc
    nlinarith [h.n_pos, h.sq_L_le_n]
  rw [le_div_iff₀ h.L_pos]
  have hp2 : 0 ≤ p ^ 2 * L := mul_nonneg (sq_nonneg p) h.L_pos.le
  calc (m : ℝ) * p ^ 2 * L = m * (p ^ 2 * L) := by ring
    _ ≤ (n / L ^ 2 + 1) * (p ^ 2 * L) := mul_le_mul_of_nonneg_right h.hm2 hp2
    _ = p ^ 2 * n / L + p ^ 2 * L := by
        have := h.L_pos.ne'
        field_simp
    _ = 1 + p ^ 2 * L := by rw [h.p_sq, div_self h.L_pos.ne']
    _ ≤ 2 := by linarith

theorem pm_ge (h : Basic n L w p m s K b₀) : w / L ^ 2 ≤ p * m :=
  calc w / L ^ 2 = p * (n / L ^ 2) := by rw [← h.hpn]; ring
    _ ≤ p * m := mul_le_mul_of_nonneg_left h.hm1 h.p_pos.le

theorem pm_le (h : Basic n L w p m s K b₀) : p * m ≤ w / L ^ 2 + p :=
  calc p * m ≤ p * (n / L ^ 2 + 1) := mul_le_mul_of_nonneg_left h.hm2 h.p_pos.le
    _ = w / L ^ 2 + p := by rw [← h.hpn]; ring

theorem n_div_m_le (h : Basic n L w p m s K b₀) : (n : ℝ) / m ≤ L ^ 2 := by
  rw [div_le_iff₀ h.m_pos]
  have := (div_le_iff₀ (pow_pos h.L_pos 2)).mp h.hm1
  linarith [mul_comm (m : ℝ) (L ^ 2)]

theorem s_pos (h : Basic n L w p m s K b₀) : (0 : ℝ) < s := by linarith [h.hs1, h.hw0]

theorem one_le_s (h : Basic n L w p m s K b₀) : (1 : ℝ) ≤ s := by
  linarith [h.hs1, h.w_ge_one]

theorem ps_le (h : Basic n L w p m s K b₀) : p * s ≤ 5 * L :=
  calc p * s ≤ p * (4 * w + 1) := mul_le_mul_of_nonneg_left h.hs2 h.p_pos.le
    _ = 4 * (p * w) + p := by ring
    _ ≤ 5 * L := by rw [h.hpw]; linarith [h.p_le_one, h.one_le_L]

theorem ps_gt (h : Basic n L w p m s K b₀) : 4 * L < p * s :=
  calc 4 * L = p * (4 * w) := by rw [← h.hpw]; ring
    _ < p * s := mul_lt_mul_of_pos_left h.hs1 h.p_pos

theorem s_le (h : Basic n L w p m s K b₀) : (s : ℝ) ≤ 5 * w := by
  linarith [h.hs2, h.w_ge_one]

theorem s_sq_le (h : Basic n L w p m s K b₀) : (s : ℝ) ^ 2 ≤ 5 * s * w := by
  nlinarith [h.s_le, h.s_pos]

end Basic

end RamseyR3kShort.Construction
