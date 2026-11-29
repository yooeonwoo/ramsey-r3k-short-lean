module

public import RamseyR3kShort.Parameters
public import RamseyR3kShort.GoodProb
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

@[expose] public section

/-!
# Numerical estimates

With the parameters of `Parameters.lean`, every failure probability occurring in the proof
is at most `exp (-L)`, where `L = log n`. This file turns the asymptotic statements of the
paper ("for `n` large enough", "`= o(1)`") into explicit inequalities that follow from
the relations recorded in `Basic`.
-/

namespace RamseyR3kShort.Construction

open Finset

theorem e1_nonneg : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

theorem e1_le : Real.exp 1 - 1 ≤ 172 / 100 := by linarith [Real.exp_one_lt_d9]

/-- A factor bounded by an exponential can be absorbed into the exponent. -/
theorem mul_exp_le {a c X Y : ℝ} (ha : a ≤ Real.exp c) (hX : c + X ≤ Y) :
    a * Real.exp X ≤ Real.exp Y :=
  calc a * Real.exp X ≤ Real.exp c * Real.exp X :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
    _ = Real.exp (c + X) := (Real.exp_add _ _).symm
    _ ≤ Real.exp Y := Real.exp_le_exp.mpr hX

/-- Elementary entropy estimate from the degree-`k` term of the exponential series. -/
theorem choose_le_exp (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / k))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
    _ = ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / k) ^ k * Real.exp k := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hn' hk')]
      ring

/-- The entropy estimate for subsets of size at least `√n`. -/
theorem choose_le_exp_half {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : Real.sqrt n ≤ k) :
    (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log n / 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine (choose_le_exp n k hn hk).trans (Real.exp_le_exp.mpr ?_)
  have hratio : (n : ℝ) / k ≤ Real.sqrt n := by
    rw [div_le_iff₀ hk']
    calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn'.le).symm
      _ ≤ Real.sqrt n * k := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have hlog := Real.log_le_log (div_pos hn' hk') hratio
  rw [Real.log_sqrt hn'.le] at hlog
  exact mul_le_mul_of_nonneg_left (by linarith) hk'.le

/-- A crude bound for binomial coefficients with a small lower index. -/
theorem choose_le_exp_mul {m b : ℕ} {L : ℝ} (hm : (m : ℝ) ≤ Real.exp L) :
    (m.choose b : ℝ) ≤ Real.exp (L * b) :=
  calc (m.choose b : ℝ) ≤ (m : ℝ) ^ b := by exact_mod_cast Nat.choose_le_pow m b
    _ ≤ Real.exp L ^ b := pow_le_pow_left₀ (Nat.cast_nonneg m) hm b
    _ = Real.exp (L * b) := by rw [← Real.exp_nat_mul, mul_comm]

namespace Basic

variable {n : ℕ} {L w p : ℝ} {m s K b₀ : ℕ}

theorem m_le_exp (h : Basic n L w p m s K b₀) : (m : ℝ) ≤ Real.exp L := by
  rw [h.exp_L]
  exact h.m_le_n

theorem sqrt_n_le_w (h : Basic n L w p m s K b₀) : Real.sqrt n ≤ w := by
  refine Real.sqrt_le_iff.mpr ⟨h.hw0.le, ?_⟩
  rw [h.hw2]
  nlinarith [h.n_pos, h.one_le_L]

theorem choose_s_le (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) ≤ Real.exp (s * (1 + L / 2)) := by
  have hs : 0 < s := by exact_mod_cast h.s_pos
  have := choose_le_exp_half h.hn hs (h.sqrt_n_le_w.trans (by linarith [h.hs1, h.hw0]))
  rwa [h.hlog] at this

theorem choose_K_le (h : Basic n L w p m s K b₀) :
    (n.choose K : ℝ) ≤ Real.exp (K * (1 + L / 2)) := by
  have hK0 : (0 : ℝ) < K := by linarith [h.hK1, h.hw0]
  have hK : 0 < K := by exact_mod_cast hK0
  have := choose_le_exp_half h.hn hK (h.sqrt_n_le_w.trans (by linarith [h.hK1, h.hw0]))
  rwa [h.hlog] at this

/-- Fibres (Lemma 3.1). -/
theorem fiber_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - 3 * L ^ 2) ≤ Real.exp (-L) := by
  have h1 : (Real.exp 1 - 1) * ((n : ℝ) / m) ≤ 172 / 100 * L ^ 2 :=
    mul_le_mul e1_le h.n_div_m_le (div_nonneg h.n_pos.le h.m_pos.le) (by norm_num)
  refine mul_exp_le h.m_le_exp ?_
  nlinarith [h.hL, mul_nonneg h.L_pos.le (sub_nonneg.mpr h.hL)]

/-- Base degrees. -/
theorem deg_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) * Real.exp (((Real.exp 1 - 1) * (p * m) - 2 * (p * m)) / 2) ≤ Real.exp (-L) := by
  have hpm : 100 * L ≤ p * m := by
    refine le_trans ?_ h.pm_ge
    rw [le_div_iff₀ (pow_pos h.L_pos 2)]
    have h3 := h.w_ge 3 (by norm_num)
    have hL3 := pow_pos h.L_pos 3
    calc 100 * L * L ^ 2 = 100 * L ^ 3 := by ring
      _ ≤ 10 ^ 9 * L ^ 3 := by nlinarith
      _ ≤ w := h3
  have hpm0 : 0 ≤ p * m := by linarith [h.L_pos]
  refine mul_exp_le h.m_le_exp ?_
  have hX : ((Real.exp 1 - 1) * (p * m) - 2 * (p * m)) / 2 ≤ -2 * L := by
    rw [div_le_iff₀ two_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr e1_le) hpm0, h.L_pos]
  linarith

/-- Base codegrees. -/
theorem codeg_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - 4 * L) ≤ Real.exp (-L) := by
  have hm2 : (m : ℝ) ^ 2 ≤ Real.exp (2 * L) := by
    have h2 : Real.exp (2 * L) = Real.exp L ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    exact pow_le_pow_left₀ h.m_pos.le h.m_le_exp 2
  have h1 : (m : ℝ) * p ^ 2 ≤ 1 :=
    h.mp2_le.trans (by rw [div_le_one h.L_pos]; linarith [h.hL])
  have h0 : (0 : ℝ) ≤ m * p ^ 2 := by positivity
  have h2 : (Real.exp 1 - 1) * (m * p ^ 2) ≤ 172 / 100 * 1 :=
    mul_le_mul e1_le h1 h0 (by norm_num)
  refine mul_exp_le hm2 ?_
  linarith [h.hL]

/-- Blown-up neighbourhoods (Lemma 3.1). -/
theorem nbhd_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) * Real.exp (((Real.exp 1 - 1) * (p * n) - 2 * w) / (2 * (3 * L ^ 2))) ≤
      Real.exp (-L) := by
  have h3 := h.w_ge 3 (by norm_num)
  have hL3 := pow_pos h.L_pos 3
  have hL2 := pow_pos h.L_pos 2
  refine mul_exp_le h.m_le_exp ?_
  have hX : ((Real.exp 1 - 1) * (p * n) - 2 * w) / (2 * (3 * L ^ 2)) ≤ -2 * L := by
    rw [h.hpn, div_le_iff₀ (by positivity)]
    have h4 : -2 * L * (2 * (3 * L ^ 2)) = -12 * L ^ 3 := by ring
    rw [h4]
    nlinarith [mul_nonneg (sub_nonneg.mpr e1_le) h.hw0.le]
  linarith

/-- The medium class (Lemma 3.2). -/
theorem medium_term (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) * ((m.choose b₀ : ℝ) *
      Real.exp (((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) ≤
      Real.exp (-L) := by
  have hS := h.one_le_s
  have hS0 := h.s_pos
  have hL := h.hL
  have hL0 := h.L_pos
  have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have hLb : L * b₀ ≤ 100 * s + L := by
    calc L * b₀ ≤ L * (100 * s / L + 1) := mul_le_mul_of_nonneg_left h.hb2 hL0.le
      _ = 100 * s + L := by
        have := hL0.ne'
        field_simp
  have hpbs : p * (b₀ * s) ≤ 500 * s + 5 * L := by
    calc p * (b₀ * s) = (p * s) * b₀ := by ring
      _ ≤ (5 * L) * b₀ := mul_le_mul_of_nonneg_right h.ps_le hb0
      _ = 5 * (L * b₀) := by ring
      _ ≤ 5 * (100 * s + L) := by linarith
      _ = _ := by ring
  have hnum : (Real.exp 1 - 1) * (p * (b₀ * s)) ≤ 860 * s + 86 / 10 * L := by
    have h0 : (0 : ℝ) ≤ p * (b₀ * s) := by
      have := h.p_pos
      positivity
    calc _ ≤ 172 / 100 * (p * (b₀ * s)) := mul_le_mul_of_nonneg_right e1_le h0
      _ ≤ 172 / 100 * (500 * s + 5 * L) := by linarith
      _ = _ := by ring
  have hL3 : (1000 : ℝ) ≤ L ^ 3 :=
    calc (1000 : ℝ) ≤ 2000 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hA : 1000 * (s : ℝ) ≤ s * L ^ 3 := by nlinarith
  have hB : 10 * L ≤ s * L ^ 3 := by
    have h1 : 10 * L ≤ L ^ 3 := by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    nlinarith [pow_pos hL0 3]
  have hX : ((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)) ≤
      -16 * s * L := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : -16 * (s : ℝ) * L * (2 * (3 * L ^ 2)) = -96 * (s * L ^ 3) := by ring
    rw [h4]
    linarith
  have hSL : 2000 * (s : ℝ) ≤ s * L := by nlinarith
  have hSL2 : 4 * L ≤ s * L := by nlinarith [h.hs1, h.w_ge_one]
  have h1 := h.choose_s_le
  have h2 : (m.choose b₀ : ℝ) ≤ Real.exp (L * b₀) := choose_le_exp_mul h.m_le_exp
  calc _ ≤ Real.exp (s * (1 + L / 2)) * (Real.exp (L * b₀) * Real.exp
          (((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = Real.exp (s * (1 + L / 2) + (L * b₀ +
          ((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)

/-- The small class (Lemma 3.2). -/
theorem small_term (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) * Real.exp (((Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) -
      s * w / 100) / ((L ^ 4) ^ 2 / 2)) ≤ Real.exp (-L) := by
  have hS := h.one_le_s
  have hS0 := h.s_pos
  have hL := h.hL
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hsw : 0 < (s : ℝ) * w := mul_pos hS0 hw0
  have hmean : (m : ℝ) * ((s : ℝ) ^ 2 / 2 * p ^ 2) ≤ 5 * s * w / L := by
    calc (m : ℝ) * ((s : ℝ) ^ 2 / 2 * p ^ 2) = (m * p ^ 2) * ((s : ℝ) ^ 2 / 2) := by ring
      _ ≤ (2 / L) * (5 * s * w / 2) :=
        mul_le_mul h.mp2_le (by linarith [h.s_sq_le]) (by positivity) (by positivity)
      _ = 5 * s * w / L := by
        have := hL0.ne'
        field_simp
  have hnum : (Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) ≤ s * w / 200 := by
    have h0 : (0 : ℝ) ≤ m * ((s : ℝ) ^ 2 / 2 * p ^ 2) := by positivity
    calc _ ≤ 172 / 100 * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) :=
          mul_le_mul_of_nonneg_right e1_le h0
      _ ≤ 172 / 100 * (5 * s * w / L) := by linarith
      _ = 86 / 10 * (s * w) / L := by ring
      _ ≤ s * w / 200 := by
        rw [div_le_div_iff₀ hL0 (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hL hsw.le]
  have h9 := h.w_ge 9 (by norm_num)
  have hL9 := pow_pos hL0 9
  have hX : ((Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) - s * w / 100) /
      ((L ^ 4) ^ 2 / 2) ≤ -2 * s * L := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : -2 * (s : ℝ) * L * ((L ^ 4) ^ 2 / 2) = -(s * L ^ 9) := by ring
    rw [h4]
    have h5 : (s : ℝ) * (10 ^ 9 * L ^ 9) ≤ s * w := mul_le_mul_of_nonneg_left h9 hS0.le
    nlinarith [mul_pos hS0 hL9]
  have hSL : 2000 * (s : ℝ) ≤ s * L := by nlinarith
  have hSL2 : L ≤ s * L := by nlinarith
  refine mul_exp_le h.choose_s_le ?_
  linarith

/-- The exponent of Lemma 4.1 for the projections. -/
theorem proj_term (h : Basic n L w p m s K b₀) :
    (n.choose K : ℝ) * ((m.choose (s - 1) : ℝ) * (((s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 ≤
      Real.exp (-L) := by
  have hL := h.hL
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hw1 := h.w_ge_one
  have hs1 : 1 ≤ s := by exact_mod_cast h.one_le_s
  have hacast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub hs1]
    norm_num
  set a : ℕ := s - 1 with ha
  have ha1 : 4 * w - 1 < (a : ℝ) := by
    rw [hacast]
    linarith [h.hs1]
  have ha2 : (a : ℝ) ≤ 4 * w := by
    rw [hacast]
    linarith [h.hs2]
  have ha0 : (0 : ℝ) < a := by linarith
  have ha' : 0 < a := by exact_mod_cast ha0
  have hm' : 0 < m := by exact_mod_cast h.m_pos
  have hL3 : (0 : ℝ) < 4 * L ^ 3 := by positivity
  set lam := Real.log ((m : ℝ) / a) with hlamdef
  have hratio : w / (4 * L ^ 3) ≤ (m : ℝ) / a := by
    rw [div_le_div_iff₀ hL3 ha0]
    have h1 : (n : ℝ) ≤ m * L ^ 2 := (div_le_iff₀ (pow_pos hL0 2)).mp h.hm1
    calc w * a ≤ w * (4 * w) := mul_le_mul_of_nonneg_left ha2 hw0.le
      _ = 4 * (n * L) := by rw [← h.hw2]; ring
      _ ≤ 4 * (m * L ^ 2 * L) := by
        have := mul_le_mul_of_nonneg_right h1 hL0.le
        linarith
      _ = m * (4 * L ^ 3) := by ring
  have hlogw : L / 2 ≤ Real.log w := by
    have h1 : Real.log (w ^ 2) = Real.log n + Real.log L := by
      rw [h.hw2, Real.log_mul h.n_pos.ne' hL0.ne']
    rw [Real.log_pow, h.hlog] at h1
    have h2 : 0 ≤ Real.log L := Real.log_nonneg h.one_le_L
    push_cast at h1
    linarith
  have hlam : 9 / 20 * L ≤ lam := by
    have h1 := Real.log_le_log (div_pos hw0 hL3) hratio
    rw [Real.log_div hw0.ne' hL3.ne'] at h1
    linarith [h.hlog4]
  have hC1 := h.choose_K_le
  have hC2 : (m.choose a : ℝ) ≤ Real.exp (a * (1 + lam)) := choose_le_exp m a hm' ha'
  have hpow : ((a : ℝ) / m) ^ K = Real.exp (-(K * lam)) := by
    have h1 : (a : ℝ) / m = Real.exp (-lam) := by
      rw [hlamdef, ← Real.log_inv, inv_div, Real.exp_log (div_pos ha0 h.m_pos)]
    rw [h1, ← Real.exp_nat_mul]
    congr 1
    ring
  have hsq : ((m.choose a : ℝ) * ((a : ℝ) / m) ^ K) ^ 2 ≤
      Real.exp (2 * (a * (1 + lam) - K * lam)) := by
    rw [hpow]
    have h1 : (m.choose a : ℝ) * Real.exp (-(K * lam)) ≤
        Real.exp (a * (1 + lam) - K * lam) := by
      calc (m.choose a : ℝ) * Real.exp (-(K * lam))
          ≤ Real.exp (a * (1 + lam)) * Real.exp (-(K * lam)) :=
            mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le
        _ = Real.exp (a * (1 + lam) - K * lam) := by rw [← Real.exp_add, sub_eq_add_neg]
    have h2 : Real.exp (2 * (a * (1 + lam) - K * lam)) =
        Real.exp (a * (1 + lam) - K * lam) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hK1' : (K : ℝ) * (1 + L / 2) ≤ (10 * w + 1) * (1 + L / 2) :=
    mul_le_mul_of_nonneg_right h.hK2 (by linarith)
  have hKa : 6 * w * (9 / 20 * L) ≤ ((K : ℝ) - a) * lam :=
    mul_le_mul (by linarith [h.hK1]) hlam (by positivity) (by linarith [h.hK1])
  have hwL : 2000 * w ≤ w * L := by nlinarith
  have hLw := h.L_le_w
  calc _ ≤ Real.exp (K * (1 + L / 2)) * Real.exp (2 * (a * (1 + lam) - K * lam)) :=
        mul_le_mul hC1 hsq (by positivity) (Real.exp_pos _).le
    _ = Real.exp (K * (1 + L / 2) + 2 * (a * (1 + lam) - K * lam)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by nlinarith)

/-- The thresholds satisfy the side conditions of the deterministic estimates. -/
theorem valid (h : Basic n L w p m s K b₀) : (mkThr L w p m s b₀).Valid m := by
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hL1 := h.one_le_L
  refine
    { ht₁ := Real.sqrt_pos.mpr (by positivity)
      ht₂ := by
        change (0 : ℝ) ≤ L ^ 4
        positivity
      ht := ?_
      hb₀ := ?_
      hY := ?_
      hφ := by
        change (0 : ℝ) ≤ 3 * L ^ 2
        positivity
      hβ₀ := by
        change (0 : ℝ) ≤ 4 * L
        positivity
      hD := by
        change (0 : ℝ) ≤ 2 * w
        positivity
      hDb := by
        change (0 : ℝ) ≤ 2 * (p * m)
        have := h.p_pos
        positivity }
  · change L ^ 4 ≤ Real.sqrt (w * L ^ 12)
    have h1 : (L ^ 4) ^ 2 ≤ w * L ^ 12 := by
      have h2 : L ^ 8 ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
      have h3 : L ^ 12 ≤ w * L ^ 12 := by nlinarith [pow_pos hL0 12, h.w_ge_one]
      calc (L ^ 4) ^ 2 = L ^ 8 := by ring
        _ ≤ L ^ 12 := h2
        _ ≤ w * L ^ 12 := h3
    calc L ^ 4 = Real.sqrt ((L ^ 4) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (w * L ^ 12) := Real.sqrt_le_sqrt h1
  · change b₀ ≤ m
    have h3 := h.w_ge 3 (by norm_num)
    have hL2 := pow_pos hL0 2
    have hL3 := pow_pos hL0 3
    have h1 : (100 * (s : ℝ) + L) * L ^ 2 ≤ n * L := by
      rw [← h.hw2]
      have h4 : 100 * (s : ℝ) + L ≤ 501 * w := by linarith [h.s_le, h.L_le_w]
      have h5 : 501 * L ^ 2 ≤ w := by nlinarith
      calc (100 * (s : ℝ) + L) * L ^ 2 ≤ 501 * w * L ^ 2 :=
            mul_le_mul_of_nonneg_right h4 hL2.le
        _ = w * (501 * L ^ 2) := by ring
        _ ≤ w * w := mul_le_mul_of_nonneg_left h5 hw0.le
        _ = w ^ 2 := by ring
    have h2 : 100 * (s : ℝ) / L + 1 ≤ n / L ^ 2 := by
      rw [div_add_one hL0.ne', div_le_div_iff₀ hL0 hL2]
      linarith
    have h6 : (b₀ : ℝ) ≤ m := (h.hb2.trans h2).trans h.hm1
    exact_mod_cast h6
  · change 100 * (s : ℝ) * L ^ 3 ≤ b₀ * L ^ 4
    have h1 : 100 * (s : ℝ) ≤ b₀ * L := (div_le_iff₀ hL0).mp h.hb1
    calc 100 * (s : ℝ) * L ^ 3 ≤ b₀ * L * L ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = b₀ * L ^ 4 := by ring

theorem s_sub_one_le (h : Basic n L w p m s K b₀) : s - 1 ≤ m := by
  have hs1 : 1 ≤ s := by exact_mod_cast h.one_le_s
  have h3 := h.w_ge 3 (by norm_num)
  have hL0 := h.L_pos
  have hL2 := pow_pos hL0 2
  have hL3 := pow_pos hL0 3
  have h1 : 4 * w ≤ (n : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ hL2]
    have h2 : 4 * w * L ^ 2 * L ≤ n * L := by
      rw [← h.hw2]
      have h5 : 4 * L ^ 3 ≤ w := by nlinarith
      calc 4 * w * L ^ 2 * L = w * (4 * L ^ 3) := by ring
        _ ≤ w * w := mul_le_mul_of_nonneg_left h5 h.hw0.le
        _ = w ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 hL0
  have h6 : ((s - 1 : ℕ) : ℝ) ≤ m := by
    rw [Nat.cast_sub hs1]
    push_cast
    linarith [h.hs2, h.hm1]
  exact_mod_cast h6

/-- On the good event the closed pairs of both colours occupy little more than half of
the available pairs. -/
theorem closedCap_le (h : Basic n L w p m s K b₀) :
    (mkThr L w p m s b₀).closedCap ≤ 12 / 10 * s * w := by
  have hL := h.hL
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hS0 := h.s_pos
  have hsw : 0 < (s : ℝ) * w := mul_pos hS0 hw0
  set t₁ := Real.sqrt (w * L ^ 12) with ht₁
  have ht₁sq : t₁ ^ 2 = w * L ^ 12 := Real.sq_sqrt (by positivity)
  have ht₁0 : 0 < t₁ := Real.sqrt_pos.mpr (by positivity)
  have hLc : (3 * 10 ^ 6 : ℝ) ≤ L ^ 3 :=
    calc (3 * 10 ^ 6 : ℝ) ≤ 2000 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  -- the inclusion-exclusion error is a small fraction of `s`
  have hE0 : 0 ≤ (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2 := by positivity
  have hE : (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2 ≤ s / 10 := by
    rw [div_pow, ht₁sq, div_mul_eq_mul_div, div_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsw' : 6 * 10 ^ 5 * (s : ℝ) ≤ w * L ^ 3 := by nlinarith [h.s_le]
    calc (100 * (s : ℝ) * L ^ 3) ^ 2 * (4 * L * (3 * L ^ 2)) * 10
        = (6 * 10 ^ 5 * s) * (2 * s * L ^ 9) := by ring
      _ ≤ (w * L ^ 3) * (2 * s * L ^ 9) := mul_le_mul_of_nonneg_right hsw' (by positivity)
      _ = s * (w * L ^ 12 * 2) := by ring
  -- the medium class
  have hT : t₁ * (100 * s * L ^ 3) ≤ s * w / 100 := by
    have h18 := h.w_ge 18 (by norm_num)
    have h1 : t₁ * L ^ 3 ≤ w / 10 ^ 4 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, ht₁sq, div_pow, le_div_iff₀ (by positivity)]
      calc w * L ^ 12 * (L ^ 3) ^ 2 * (10 ^ 4) ^ 2 = w * (10 ^ 8 * L ^ 18) := by ring
        _ ≤ w * w := mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hL0 18]) hw0.le
        _ = w ^ 2 := by ring
    calc t₁ * (100 * s * L ^ 3) = (100 * s) * (t₁ * L ^ 3) := by ring
      _ ≤ (100 * s) * (w / 10 ^ 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = s * w / 100 := by ring
  -- the small class inside the projection
  have hL8 : (s : ℝ) * (L ^ 4) ^ 2 ≤ s * w / 100 := by
    have h8 := h.w_ge 8 (by norm_num)
    have : (L ^ 4) ^ 2 ≤ w / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (L ^ 4) ^ 2 * 100 = 100 * L ^ 8 := by ring
        _ ≤ 10 ^ 9 * L ^ 8 := by nlinarith [pow_pos hL0 8]
        _ ≤ w := h8
    calc (s : ℝ) * (L ^ 4) ^ 2 ≤ s * (w / 100) := mul_le_mul_of_nonneg_left this hS0.le
      _ = s * w / 100 := by ring
  -- the base degree is negligible
  have hpm : p * m ≤ w / 100 := by
    have h1 : w / L ^ 2 ≤ w / 200 :=
      div_le_div_of_nonneg_left hw0.le (by norm_num) (by nlinarith)
    linarith [h.pm_le, h.p_le_one, h.w_ge_one]
  have hpm0 : 0 ≤ p * m := mul_nonneg h.p_pos.le (Nat.cast_nonneg _)
  -- fibre pairs
  have hφ : 3 * L ^ 2 * s / 2 ≤ s * w / 100 := by
    have h2 := h.w_ge 2 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 hS0.le, mul_pos hS0 (pow_pos hL0 2)]
  have hsE : (s : ℝ) + (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2 ≤
      11 / 10 * s := by linarith
  have h1 : w * ((s : ℝ) + (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) ≤
      w * (11 / 10 * s) := mul_le_mul_of_nonneg_left hsE hw0.le
  have h2 : (p * m) * ((s : ℝ) + (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) ≤
      (w / 100) * (11 / 10 * s) :=
    mul_le_mul hpm hsE (by positivity) (by positivity)
  change 3 * L ^ 2 * s / 2 +
      (2 * w / 2 * ((s : ℝ) + (100 * s * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) +
        t₁ * (100 * s * L ^ 3) / 2 + s * (L ^ 4) ^ 2 / 2 + s * w / 100) +
      (2 * (p * m) / 2 * ((s : ℝ) + (100 * s * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) +
        t₁ * (100 * s * L ^ 3) / 2 + s * (L ^ 4) ^ 2 / 2 + s * w / 100) ≤ 12 / 10 * s * w
  nlinarith

/-- The final union bound over the representative sets (Lemma 4.2 and the proof of
Theorem 1.3). -/
theorem expo_term (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) * (2 * (1 - p) ^ (mkThr L w p m s b₀).forced) ≤ Real.exp (-L) := by
  have hL := h.hL
  have hS0 := h.s_pos
  have hp0 := h.p_pos
  have hp1 := h.p_le_one
  have hcap := h.closedCap_le
  have hforced : (s : ℝ) * (s - 1) / 2 - 12 / 10 * s * w - 1 ≤
      ((mkThr L w p m s b₀).forced : ℝ) := by
    have := Nat.sub_one_lt_floor
      ((s : ℝ) * (s - 1) / 2 - (mkThr L w p m s b₀).closedCap)
    change (s : ℝ) * (s - 1) / 2 - (mkThr L w p m s b₀).closedCap - 1 <
      ((mkThr L w p m s b₀).forced : ℝ) at this
    linarith
  have hpow : (1 - p) ^ (mkThr L w p m s b₀).forced ≤
      Real.exp (-(p * (mkThr L w p m s b₀).forced)) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ (mkThr L w p m s b₀).forced
        ≤ Real.exp (-p) ^ (mkThr L w p m s b₀).forced :=
          pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp (-(p * (mkThr L w p m s b₀).forced)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : p * ((s : ℝ) * (s - 1) / 2 - 12 / 10 * s * w - 1) ≤
      p * ((mkThr L w p m s b₀).forced : ℝ) := mul_le_mul_of_nonneg_left hforced hp0.le
  have hpS1 : 4 * L - 1 ≤ p * ((s : ℝ) - 1) := by linarith [h.ps_gt]
  have hmulS : (s : ℝ) * (4 * L - 1) ≤ s * (p * ((s : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hpS1 hS0.le
  have hSpw : (s : ℝ) * (p * w) = s * L := by rw [h.hpw]
  have hSL1 : 2000 * (s : ℝ) ≤ s * L := by nlinarith
  have hSL2 : 10 * L ≤ s * L := by nlinarith [h.hs1, h.w_ge_one, h.L_pos]
  calc _ ≤ Real.exp (s * (1 + L / 2)) *
          (Real.exp 1 * Real.exp (-(p * (mkThr L w p m s b₀).forced))) :=
        mul_le_mul h.choose_s_le (mul_le_mul h2 hpow (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = Real.exp (s * (1 + L / 2) + (1 + -(p * (mkThr L w p m s b₀).forced))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by nlinarith)

/-- The six failure probabilities of the good event for one colour are all small. -/
theorem badBound_le (h : Basic n L w p m s K b₀) :
    badBound (mkThr L w p m s b₀) n m p ≤ 6 * Real.exp (-L) := by
  have h1 := h.fiber_term
  have h2 := h.deg_term
  have h3 := h.codeg_term
  have h4 := h.nbhd_term
  have h5 := h.medium_term
  have h6 := h.small_term
  change (m : ℝ) * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - 3 * L ^ 2) +
    m * Real.exp (((Real.exp 1 - 1) * (p * m) - 2 * (p * m)) / 2) +
    (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - 4 * L) +
    m * Real.exp (((Real.exp 1 - 1) * (p * n) - 2 * w) / (2 * (3 * L ^ 2))) +
    (n.choose s) * ((m.choose b₀) *
      Real.exp (((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) +
    (n.choose s) *
      Real.exp (((Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) - s * w / 100) /
        ((L ^ 4) ^ 2 / 2)) ≤ 6 * Real.exp (-L)
  linarith

theorem exp_neg_L_lt (h : Basic n L w p m s K b₀) : 14 * Real.exp (-L) < 1 := by
  have h1 : (2001 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L, h.hL]
  rw [Real.exp_neg]
  have h2 : (Real.exp L)⁻¹ ≤ (2001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
  linarith [show (14 : ℝ) * (2001 : ℝ)⁻¹ < 1 by norm_num]

end Basic

end RamseyR3kShort.Construction
