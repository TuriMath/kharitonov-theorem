import Mathlib
import Theorems.KharitonovTheorem.A
import Theorems.KharitonovTheorem.B
import Theorems.KharitonovTheorem.Equiv
import Theorems.KharitonovTheorem.Rect
import Theorems.KharitonovTheorem.Phase

/-!
# Kharitonov: zero exclusion on the imaginary axis (Euler)

If the four Kharitonov polynomials are stable, no member of the family vanishes at `iω`.
-/

namespace TuriMath.KharitonovTheorem.Core

open Polynomial Complex
open _root_.TuriMath.KharitonovTheorem.Equiv

/-- Polar form of a stable real polynomial on the imaginary axis. -/
lemma polar (p : ℝ[X]) (hst : ∀ z : ℂ, aeval z p = 0 → z.re < 0) (hn : 0 < p.natDegree) :
    ∃ φ ρ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ ω, 0 < ρ ω) ∧
      φ 0 = Complex.arg (p.coeff 0 : ℂ) ∧
      ∀ ω : ℝ, (aeval ((ω : ℂ) * I) p).re = ρ ω * Real.cos (φ ω) ∧
        (aeval ((ω : ℂ) * I) p).im = ρ ω * Real.sin (φ ω) := by
  obtain ⟨φ, ρ, hc, hm, hρ, h0, hf⟩ := Phase.phase p hst hn
  set a0 : ℂ := (p.coeff 0 : ℂ) with ha0
  have ha0ne : a0 ≠ 0 := by
    intro h
    have : aeval (0 : ℂ) p = 0 := by
      rw [← coeff_zero_eq_aeval_zero' p]; simpa [ha0] using h
    have := hst 0 this
    simp at this
  have hnorm : 0 < ‖a0‖ := norm_pos_iff.2 ha0ne
  refine ⟨fun ω => φ ω + Complex.arg a0, fun ω => ‖a0‖ * ρ ω, hc.add continuous_const,
    fun x y hxy => by have := hm hxy; simp only; linarith,
    fun ω => mul_pos hnorm (hρ ω), by simp [h0], fun ω => ?_⟩
  have h1 : aeval ((ω : ℂ) * I) p = ((‖a0‖ * ρ ω : ℝ) : ℂ) * exp (((φ ω + Complex.arg a0 : ℝ) : ℂ) * I) := by
    rw [hf ω]
    have h := norm_mul_exp_arg_mul_I a0
    push_cast
    rw [add_mul, Complex.exp_add]
    linear_combination (((ρ ω : ℂ) * exp ((φ ω : ℂ) * I))) * h.symm
  rw [h1]
  constructor
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- real part of `(iω)^i` -/
noncomputable def w (ω : ℝ) (i : ℕ) : ℝ := (((ω : ℂ) * I) ^ i).re
/-- imaginary part of `(iω)^i` -/
noncomputable def v (ω : ℝ) (i : ℕ) : ℝ := (((ω : ℂ) * I) ^ i).im

lemma pow_mod4 (ω : ℝ) (i : ℕ) :
    ((ω : ℂ) * I) ^ i = ((ω ^ (4 * (i / 4)) : ℝ) : ℂ) * ((ω : ℂ) * I) ^ (i % 4) := by
  conv_lhs => rw [← Nat.div_add_mod i 4, pow_add, pow_mul]
  have : ((ω : ℂ) * I) ^ 4 = ((ω ^ 4 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_pow_four]; push_cast; ring
  rw [this]; push_cast; ring

lemma wv_mod (ω : ℝ) (hω : 0 ≤ ω) (i : ℕ) :
    (i % 4 = 0 → 0 ≤ w ω i ∧ v ω i = 0) ∧ (i % 4 = 1 → w ω i = 0 ∧ 0 ≤ v ω i) ∧
    (i % 4 = 2 → w ω i ≤ 0 ∧ v ω i = 0) ∧ (i % 4 = 3 → w ω i = 0 ∧ v ω i ≤ 0) := by
  have hq : 0 ≤ ω ^ (4 * (i / 4)) := pow_nonneg hω _
  have key := pow_mod4 ω i
  generalize ω ^ (4 * (i / 4)) = Q at hq key
  have p2 : ((ω : ℂ) * I) ^ 2 = ((-(ω ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have p3 : ((ω : ℂ) * I) ^ 3 = ((-(ω ^ 3) : ℝ) : ℂ) * I := by
    rw [pow_succ, p2]; push_cast; rw [mul_pow] at *; ring_nf
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [w, v, key, h, pow_zero]; simpa using hq
  · simp only [w, v, key, h, pow_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> nlinarith [mul_nonneg hq hω]
  · simp only [w, v, key, h, p2, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> nlinarith [mul_nonneg hq (sq_nonneg ω)]
  · simp only [w, v, key, h, p3, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> nlinarith [mul_nonneg hq (pow_nonneg hω 3)]

lemma w_odd (ω : ℝ) (i : ℕ) (h : i % 2 = 1) : w ω i = 0 := by
  have key := pow_mod4 ω i
  have p3 : ((ω : ℂ) * I) ^ 3 = ((-(ω ^ 3) : ℝ) : ℂ) * I := by
    rw [pow_succ, show ((ω : ℂ) * I) ^ 2 = ((-(ω ^ 2) : ℝ) : ℂ) by
      rw [mul_pow, Complex.I_sq]; push_cast; ring]; push_cast; ring
  rcases (by omega : i % 4 = 1 ∨ i % 4 = 3) with h4 | h4
  · simp only [w, key, h4, pow_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  · simp only [w, key, h4, p3, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring

lemma v_even (ω : ℝ) (i : ℕ) (h : i % 2 = 0) : v ω i = 0 := by
  have key := pow_mod4 ω i
  have p2 : ((ω : ℂ) * I) ^ 2 = ((-(ω ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 2) with h4 | h4
  · simp only [v, key, h4, pow_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]; ring
  · simp only [v, key, h4, p2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

lemma re_eval (n : ℕ) (a : ℕ → ℝ) (ω : ℝ) :
    (B.eval n a ((ω : ℂ) * I)).re = ∑ i ∈ Finset.range (n + 1), a i * w ω i := by
  simp [B.eval, Complex.re_sum, w]

lemma im_eval (n : ℕ) (a : ℕ → ℝ) (ω : ℝ) :
    (B.eval n a ((ω : ℂ) * I)).im = ∑ i ∈ Finset.range (n + 1), a i * v ω i := by
  simp [B.eval, Complex.im_sum, v]

lemma term_bounds (ω : ℝ) (hω : 0 ≤ ω) (l u a : ℕ → ℝ) (i : ℕ) (h1 : l i ≤ a i) (h2 : a i ≤ u i) :
    B.k₁ l u i * w ω i ≤ a i * w ω i ∧ a i * w ω i ≤ B.k₂ l u i * w ω i ∧
    B.k₁ l u i * v ω i ≤ a i * v ω i ∧ a i * v ω i ≤ B.k₂ l u i * v ω i := by
  obtain ⟨c0, c1, c2, c3⟩ := wv_mod ω hω i
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h
  · obtain ⟨hw, hv⟩ := c0 h
    have e1 : B.k₁ l u i = l i := by simp [B.k₁, h]
    have e2 : B.k₂ l u i = u i := by simp [B.k₂, h]
    rw [e1, e2, hv]
    exact ⟨mul_le_mul_of_nonneg_right h1 hw, mul_le_mul_of_nonneg_right h2 hw, by simp, by simp⟩
  · obtain ⟨hw, hv⟩ := c1 h
    have e1 : B.k₁ l u i = l i := by simp [B.k₁, h]
    have e2 : B.k₂ l u i = u i := by simp [B.k₂, h]
    rw [e1, e2, hw]
    exact ⟨by simp, by simp, mul_le_mul_of_nonneg_right h1 hv, mul_le_mul_of_nonneg_right h2 hv⟩
  · obtain ⟨hw, hv⟩ := c2 h
    have e1 : B.k₁ l u i = u i := by simp [B.k₁, h]
    have e2 : B.k₂ l u i = l i := by simp [B.k₂, h]
    rw [e1, e2, hv]
    exact ⟨mul_le_mul_of_nonpos_right h2 hw, mul_le_mul_of_nonpos_right h1 hw, by simp, by simp⟩
  · obtain ⟨hw, hv⟩ := c3 h
    have e1 : B.k₁ l u i = u i := by simp [B.k₁, h]
    have e2 : B.k₂ l u i = l i := by simp [B.k₂, h]
    rw [e1, e2, hw]
    exact ⟨by simp, by simp, mul_le_mul_of_nonpos_right h2 hv, mul_le_mul_of_nonpos_right h1 hv⟩

lemma bounds (n : ℕ) (l u a : ℕ → ℝ) (ω : ℝ) (hω : 0 ≤ ω) (ha : B.InFamily n l u a) :
    (B.eval n (B.k₁ l u) ((ω : ℂ) * I)).re ≤ (B.eval n a ((ω : ℂ) * I)).re ∧
    (B.eval n a ((ω : ℂ) * I)).re ≤ (B.eval n (B.k₂ l u) ((ω : ℂ) * I)).re ∧
    (B.eval n (B.k₁ l u) ((ω : ℂ) * I)).im ≤ (B.eval n a ((ω : ℂ) * I)).im ∧
    (B.eval n a ((ω : ℂ) * I)).im ≤ (B.eval n (B.k₂ l u) ((ω : ℂ) * I)).im := by
  rw [re_eval, re_eval, re_eval, im_eval, im_eval, im_eval]
  have T : ∀ i ∈ Finset.range (n + 1), _ := fun i hi =>
    term_bounds ω hω l u a i (ha i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).1
      (ha i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2
  exact ⟨Finset.sum_le_sum fun i hi => (T i hi).1, Finset.sum_le_sum fun i hi => (T i hi).2.1,
    Finset.sum_le_sum fun i hi => (T i hi).2.2.1, Finset.sum_le_sum fun i hi => (T i hi).2.2.2⟩

lemma corner_eq (n : ℕ) (l u : ℕ → ℝ) (ω : ℝ) :
    (B.eval n (B.k₁ l u) ((ω : ℂ) * I)).re = (B.eval n (B.k₃ l u) ((ω : ℂ) * I)).re ∧
    (B.eval n (B.k₂ l u) ((ω : ℂ) * I)).re = (B.eval n (B.k₄ l u) ((ω : ℂ) * I)).re ∧
    (B.eval n (B.k₁ l u) ((ω : ℂ) * I)).im = (B.eval n (B.k₄ l u) ((ω : ℂ) * I)).im ∧
    (B.eval n (B.k₂ l u) ((ω : ℂ) * I)).im = (B.eval n (B.k₃ l u) ((ω : ℂ) * I)).im := by
  rw [re_eval, re_eval, re_eval, re_eval, im_eval, im_eval, im_eval, im_eval]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, Finset.sum_congr rfl fun i _ => ?_,
    Finset.sum_congr rfl fun i _ => ?_, Finset.sum_congr rfl fun i _ => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have : i % 4 = 0 ∨ i % 4 = 2 := by omega
      rcases this with h4 | h4 <;> simp [B.k₁, B.k₃, h4]
    · rw [w_odd ω i h]; simp
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have : i % 4 = 0 ∨ i % 4 = 2 := by omega
      rcases this with h4 | h4 <;> simp [B.k₂, B.k₄, h4]
    · rw [w_odd ω i h]; simp
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [v_even ω i h]; simp
    · have : i % 4 = 1 ∨ i % 4 = 3 := by omega
      rcases this with h4 | h4 <;> simp [B.k₁, B.k₄, h4]
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [v_even ω i h]; simp
    · have : i % 4 = 1 ∨ i % 4 = 3 := by omega
      rcases this with h4 | h4 <;> simp [B.k₂, B.k₃, h4]

lemma natDegree_toPoly_eq (n : ℕ) (c : ℕ → ℝ) (hcn : c n ≠ 0) : (toPoly n c).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_toPoly n c) (by rw [coeff_toPoly]; simpa using hcn)

lemma eval_toPoly_real (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (toPoly n c).eval t = ∑ i ∈ Finset.range (n + 1), c i * t ^ i := by
  simp [toPoly, Polynomial.eval_finsetSum]

/-- A stable polynomial has constant term of the same sign as its leading coefficient. -/
lemma sign0 (n : ℕ) (c : ℕ → ℝ) (hst : B.Stable n c) (hcn : c n ≠ 0) : 0 < c 0 * c n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using mul_self_pos.2 hcn
  set Q : ℝ[X] := C (c n) * toPoly n c with hQ
  have hdeg : (toPoly n c).natDegree = n := natDegree_toPoly_eq n c hcn
  have hQdeg : Q.natDegree = n := by rw [hQ, natDegree_C_mul hcn, hdeg]
  have hlc : Q.leadingCoeff = c n * c n := by
    rw [hQ, leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hdeg, coeff_toPoly]; simp
  have hQeval : ∀ t : ℝ, Q.eval t = c n * ∑ i ∈ Finset.range (n + 1), c i * t ^ i := by
    intro t; rw [hQ, eval_mul, eval_C, eval_toPoly_real]
  have hne : ∀ t : ℝ, 0 ≤ t → Q.eval t ≠ 0 := by
    intro t ht h0
    rw [hQeval] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact hcn h
    · have : B.eval n c (t : ℂ) = 0 := by
        have : B.eval n c (t : ℂ) = ((∑ i ∈ Finset.range (n + 1), c i * t ^ i : ℝ) : ℂ) := by
          simp [B.eval]
        rw [this, h]; simp
      have := hst _ this
      simp at this; linarith
  have hdegpos : 0 < Q.degree := by
    rw [degree_eq_natDegree (by intro h; rw [h] at hQdeg; simp at hQdeg; omega), hQdeg]
    exact_mod_cast hn
  have hlcnn : 0 ≤ Q.leadingCoeff := by rw [hlc]; exact mul_self_nonneg _
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := Q) hdegpos hlcnn)
  obtain ⟨T, hT⟩ := (ht.eventually_gt_atTop 0).and (Filter.eventually_ge_atTop 0) |>.exists
  by_contra hcon
  rw [not_lt] at hcon
  have hQ0 : Q.eval 0 = c n * c 0 := by
    rw [hQ, eval_mul, eval_C, ← coeff_zero_eq_eval_zero, coeff_toPoly]; simp
  have hneg : Q.eval 0 < 0 := by
    have h1 := hne 0 le_rfl
    rw [hQ0] at h1 ⊢
    exact lt_of_le_of_ne (by linarith [mul_comm (c n) (c 0)]) h1
  obtain ⟨t, ht1, ht2⟩ := intermediate_value_Icc hT.2 Q.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Q.eval 0) (Q.eval T) from ⟨hneg.le, hT.1.le⟩)
  exact hne t ht1.1 ht2

lemma polar_B (n : ℕ) (c : ℕ → ℝ) (hst : B.Stable n c) (hcn : c n ≠ 0) (hn : 0 < n) :
    ∃ φ ρ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ ω, 0 < ρ ω) ∧
      φ 0 = Complex.arg (c 0 : ℂ) ∧
      ∀ ω : ℝ, (B.eval n c ((ω : ℂ) * I)).re = ρ ω * Real.cos (φ ω) ∧
        (B.eval n c ((ω : ℂ) * I)).im = ρ ω * Real.sin (φ ω) := by
  have hdeg : (toPoly n c).natDegree = n := natDegree_toPoly_eq n c hcn
  obtain ⟨φ, ρ, h1, h2, h3, h4, h5⟩ := polar (toPoly n c)
    (fun z hz => hst z (by rw [← aeval_toPoly]; exact hz)) (by rw [hdeg]; exact hn)
  refine ⟨φ, ρ, h1, h2, h3, ?_, fun ω => ?_⟩
  · rw [h4, coeff_toPoly]; simp
  · rw [← aeval_toPoly]; exact h5 ω

lemma sgn_trans {x y z : ℝ} (h1 : 0 < x * y) (h2 : 0 < y * z) : 0 < x * z := by
  have hy : y ≠ 0 := by rintro rfl; simp at h1
  have hy2 : 0 < y ^ 2 := by positivity
  have : 0 < (x * z) * y ^ 2 := by nlinarith [mul_pos h1 h2]
  exact (mul_pos_iff_of_pos_right hy2).1 this

lemma arg_real_eq {x y : ℝ} (h : 0 < x * y) : Complex.arg (x : ℂ) = Complex.arg (y : ℂ) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hy : y < 0 := by nlinarith
    rw [Complex.arg_ofReal_of_neg hx, Complex.arg_ofReal_of_neg hy]
  · simp [hx] at h
  · have hy : 0 < y := by nlinarith
    rw [Complex.arg_ofReal_of_nonneg hx.le, Complex.arg_ofReal_of_nonneg hy.le]

lemma lead_signs (n : ℕ) (l u : ℕ → ℝ) (hlu : l n ≤ u n) (hn : (0 : ℝ) ∉ Set.Icc (l n) (u n)) :
    0 < l n * u n ∧ 0 < l n * l n := by
  have hl : l n ≠ 0 := by
    intro h; apply hn; rw [h]; exact ⟨le_rfl, by rwa [h] at hlu⟩
  have hsq : 0 < l n * l n := mul_self_pos.2 hl
  refine ⟨?_, hsq⟩
  rcases lt_or_gt_of_ne hl with h | h
  · have : u n < 0 := by
      by_contra hc; rw [not_lt] at hc; exact hn ⟨h.le, hc⟩
    nlinarith
  · nlinarith

lemma corner_n (n : ℕ) (l u : ℕ → ℝ) (hlu : l n ≤ u n) (hn : (0 : ℝ) ∉ Set.Icc (l n) (u n))
    (f : ℕ → ℝ) (hf : f n = l n ∨ f n = u n) : 0 < f n * l n ∧ f n ≠ 0 := by
  obtain ⟨h1, h2⟩ := lead_signs n l u hlu hn
  rcases hf with h | h <;> rw [h]
  · exact ⟨h2, fun h0 => by rw [h0] at h2; simp at h2⟩
  · exact ⟨by rw [mul_comm]; exact h1, fun h0 => by rw [h0] at h1; simp at h1⟩

lemma signs (n : ℕ) (l u : ℕ → ℝ) (hlu : l n ≤ u n) (hn : (0 : ℝ) ∉ Set.Icc (l n) (u n))
    (s1 : B.Stable n (B.k₁ l u)) (s2 : B.Stable n (B.k₂ l u)) :
    0 < l 0 * l n ∧ 0 < u 0 * l n ∧ 0 < l 0 * u 0 := by
  have k1n : B.k₁ l u n = l n ∨ B.k₁ l u n = u n := by
    unfold B.k₁; split_ifs <;> simp
  have k2n : B.k₂ l u n = l n ∨ B.k₂ l u n = u n := by
    unfold B.k₂; split_ifs <;> simp
  obtain ⟨c1, n1⟩ := corner_n n l u hlu hn _ k1n
  obtain ⟨c2, n2⟩ := corner_n n l u hlu hn _ k2n
  have z1 := sign0 n _ s1 n1
  have z2 := sign0 n _ s2 n2
  have e1 : B.k₁ l u 0 = l 0 := by simp [B.k₁]
  have e2 : B.k₂ l u 0 = u 0 := by simp [B.k₂]
  rw [e1] at z1
  rw [e2] at z2
  have h1 := sgn_trans z1 c1
  have h2 := sgn_trans z2 c2
  refine ⟨h1, h2, sgn_trans h1 (by rw [mul_comm]; exact h2)⟩

lemma eval_conj (n : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    B.eval n a ((starRingEnd ℂ) z) = (starRingEnd ℂ) (B.eval n a z) := by
  simp [B.eval, map_sum, map_mul, map_pow, Complex.conj_ofReal]

/-- Zero exclusion: with the four Kharitonov polynomials stable, no member of the interval family
vanishes on the imaginary axis. -/
theorem no_imag_root (n : ℕ) (l u : ℕ → ℝ) (hlu : ∀ i ≤ n, l i ≤ u i)
    (hn : (0 : ℝ) ∉ Set.Icc (l n) (u n))
    (s1 : B.Stable n (B.k₁ l u)) (s2 : B.Stable n (B.k₂ l u))
    (s3 : B.Stable n (B.k₃ l u)) (s4 : B.Stable n (B.k₄ l u))
    (a : ℕ → ℝ) (ha : B.InFamily n l u a) (ω : ℝ) : B.eval n a ((ω : ℂ) * I) ≠ 0 := by
  obtain ⟨hl0, hu0, hlu0⟩ := signs n l u (hlu n le_rfl) hn s1 s2
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · -- constant polynomial
    have : B.eval 0 a ((ω : ℂ) * I) = (a 0 : ℂ) := by simp [B.eval]
    rw [this]
    have h0 := ha 0 le_rfl
    have : a 0 ≠ 0 := by
      intro h; apply hn; rw [h] at h0; exact ⟨h0.1, h0.2⟩
    exact_mod_cast this
  have key : ∀ x : ℝ, 0 ≤ x → B.eval n a ((x : ℂ) * I) ≠ 0 := by
    intro x hx hz
    obtain ⟨φ1, ρ1, c1, m1, p1, i1, f1⟩ := polar_B n _ s1 (corner_n n l u (hlu n le_rfl) hn _
      (by unfold B.k₁; split_ifs <;> simp)).2 hn1
    obtain ⟨φ2, ρ2, c2, m2, p2, i2, f2⟩ := polar_B n _ s2 (corner_n n l u (hlu n le_rfl) hn _
      (by unfold B.k₂; split_ifs <;> simp)).2 hn1
    obtain ⟨φ3, ρ3, c3, m3, p3, i3, f3⟩ := polar_B n _ s3 (corner_n n l u (hlu n le_rfl) hn _
      (by unfold B.k₃; split_ifs <;> simp)).2 hn1
    obtain ⟨φ4, ρ4, c4, m4, p4, i4, f4⟩ := polar_B n _ s4 (corner_n n l u (hlu n le_rfl) hn _
      (by unfold B.k₄; split_ifs <;> simp)).2 hn1
    have k10 : B.k₁ l u 0 = l 0 := by simp [B.k₁]
    have k20 : B.k₂ l u 0 = u 0 := by simp [B.k₂]
    have k30 : B.k₃ l u 0 = l 0 := by simp [B.k₃]
    have k40 : B.k₄ l u 0 = u 0 := by simp [B.k₄]
    rw [k10] at i1; rw [k20] at i2; rw [k30] at i3; rw [k40] at i4
    have au : Complex.arg (l 0 : ℂ) = Complex.arg (u 0 : ℂ) := arg_real_eq hlu0
    obtain ⟨b1, b2, b3, b4⟩ := bounds n l u a x hx ha
    obtain ⟨q1, q2, q3, q4⟩ := corner_eq n l u x
    have hre : (B.eval n a ((x : ℂ) * I)).re = 0 := by rw [hz]; simp
    have him : (B.eval n a ((x : ℂ) * I)).im = 0 := by rw [hz]; simp
    refine Rect.rect (a := fun y => (B.eval n (B.k₁ l u) ((y : ℂ) * I)).re)
      (b := fun y => (B.eval n (B.k₂ l u) ((y : ℂ) * I)).re)
      (c := fun y => (B.eval n (B.k₁ l u) ((y : ℂ) * I)).im)
      (d := fun y => (B.eval n (B.k₂ l u) ((y : ℂ) * I)).im)
      c1 c2 c3 c4 m1 m2 m3 m4 p1 p2 p3 p4
      (fun y => (f1 y).1.symm) (fun y => (f1 y).2.symm)
      (fun y => by rw [← (f3 y).1]; exact (corner_eq n l u y).1.symm)
      (fun y => by rw [← (f3 y).2]; exact (corner_eq n l u y).2.2.2.symm)
      (fun y => (f2 y).1.symm) (fun y => (f2 y).2.symm)
      (fun y => by rw [← (f4 y).1]; exact (corner_eq n l u y).2.1.symm)
      (fun y => by rw [← (f4 y).2]; exact (corner_eq n l u y).2.2.1.symm)
      (by rw [i1, i3]) (by rw [i3, i2, au]) (by rw [i2, i4]) x hx
      (by beta_reduce; linarith [b1, b2]) (by beta_reduce; linarith [b3, b4])
      (by beta_reduce; linarith) (by beta_reduce; linarith) (by beta_reduce; linarith)
      (by beta_reduce; linarith)
  rcases lt_trichotomy ω 0 with h | h | h
  · intro hz
    apply key (-ω) (by linarith)
    have : ((-ω : ℝ) : ℂ) * I = (starRingEnd ℂ) ((ω : ℂ) * I) := by simp
    rw [this, eval_conj, hz]; simp
  · subst h; exact key 0 le_rfl
  · exact key ω h.le

end TuriMath.KharitonovTheorem.Core
