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

end TuriMath.KharitonovTheorem.Core
