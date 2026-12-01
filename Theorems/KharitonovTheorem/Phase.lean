import Mathlib

/-!
# Kharitonov: the phase of a Hurwitz-stable polynomial on the imaginary axis (Euler)

For `p` real with all complex roots in `Re < 0` and `natDegree ≥ 1`: along `ω ↦ p(iω)` the argument
is a continuous strictly increasing real function (a continuous lift), and the modulus is positive.
-/

namespace TuriMath.KharitonovTheorem.Phase

open Polynomial Complex

lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  have h1 : |arg z| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.1 h1).1 (abs_lt.1 h1).2]

/-- the angle of `iω - r` for a root `r` with negative real part -/
lemma arg_term {r : ℂ} (hr : r.re < 0) (ω : ℝ) :
    arg ((ω : ℂ) * I - r) = Real.arctan ((ω - r.im) / (-r.re)) := by
  have hre : ((ω : ℂ) * I - r).re = -r.re := by simp
  have him : ((ω : ℂ) * I - r).im = ω - r.im := by simp
  rw [arg_eq_arctan_of_re_pos (by rw [hre]; linarith), hre, him]

lemma term_strictMono {r : ℂ} (hr : r.re < 0) : StrictMono (fun ω : ℝ => arg ((ω : ℂ) * I - r)) := by
  simp_rw [arg_term hr]
  intro x y hxy
  have : 0 < -r.re := by linarith
  apply Real.arctan_strictMono
  exact div_lt_div_of_pos_right (by linarith) this

lemma term_continuous {r : ℂ} (hr : r.re < 0) : Continuous (fun ω : ℝ => arg ((ω : ℂ) * I - r)) := by
  simp_rw [arg_term hr]
  fun_prop

lemma sum_props (s : Multiset ℂ) (hs : ∀ r ∈ s, r.re < 0) :
    Continuous (fun ω : ℝ => (s.map (fun r => arg ((ω : ℂ) * I - r))).sum) ∧
    Monotone (fun ω : ℝ => (s.map (fun r => arg ((ω : ℂ) * I - r))).sum) ∧
    (s ≠ 0 → StrictMono (fun ω : ℝ => (s.map (fun r => arg ((ω : ℂ) * I - r))).sum)) := by
  induction s using Multiset.induction_on with
  | empty => simp [monotone_const, continuous_const]
  | cons a s ih =>
    have ha : a.re < 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨c, m, -⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨(term_continuous ha).add c, (term_strictMono ha).monotone.add m, fun _ => ?_⟩
    exact (term_strictMono ha).add_monotone m

lemma prod_polar (s : Multiset ℂ) (ω : ℝ) :
    (s.map (fun r => (ω : ℂ) * I - r)).prod =
      (((s.map (fun r => ‖(ω : ℂ) * I - r‖)).prod : ℝ) : ℂ) *
        exp ((((s.map (fun r => arg ((ω : ℂ) * I - r))).sum : ℝ) : ℂ) * I) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih]
    have h := norm_mul_exp_arg_mul_I ((ω : ℂ) * I - a)
    set z : ℂ := (ω : ℂ) * I - a with hz
    set N : ℝ := (s.map (fun r => ‖(ω : ℂ) * I - r‖)).prod
    set T : ℝ := (s.map (fun r => arg ((ω : ℂ) * I - r))).sum
    have key : exp ((((arg z + T : ℝ)) : ℂ) * I) = exp ((arg z : ℂ) * I) * exp ((T : ℂ) * I) := by
      push_cast; rw [add_mul, exp_add]
    rw [key]
    push_cast
    linear_combination (-((N : ℂ) * exp ((T : ℂ) * I))) * h

/-- Phase lemma: for a stable real polynomial of positive degree, `p(iω) = p(0) ρ(ω) e^{iφ(ω)}` with
`ρ > 0` and `φ` continuous, strictly increasing, `φ 0 = 0`. -/
lemma phase (p : ℝ[X]) (hst : ∀ z : ℂ, aeval z p = 0 → z.re < 0) (hn : 0 < p.natDegree) :
    ∃ φ ρ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ ω, 0 < ρ ω) ∧ φ 0 = 0 ∧
      ∀ ω : ℝ, aeval ((ω : ℂ) * I) p = (p.coeff 0 : ℂ) * ((ρ ω : ℂ) * exp ((φ ω : ℂ) * I)) := by
  set q : ℂ[X] := p.map (algebraMap ℝ ℂ) with hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hn
  have hq0 : q ≠ 0 := by
    rw [hq]; exact (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp0
  have hqdeg : q.natDegree = p.natDegree := natDegree_map _
  have hcard : Multiset.card q.roots = q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have haev : ∀ z : ℂ, aeval z p = q.leadingCoeff * (q.roots.map (fun r => z - r)).prod := by
    intro z
    have : aeval z p = q.eval z := by
      rw [hq, aeval_def, eval₂_eq_eval_map]
    rw [this]
    conv_lhs => rw [← hprod]
    simp [eval_multiset_prod, Multiset.map_map]
  have hroots : ∀ r ∈ q.roots, r.re < 0 := by
    intro r hr
    apply hst
    have := (mem_roots hq0).1 hr
    rw [IsRoot.def, hq, eval_map, ← aeval_def] at this
    exact this
  obtain ⟨hc, -, hm⟩ := sum_props q.roots hroots
  have hne : q.roots ≠ 0 := by
    intro h; rw [h] at hcard; simp at hcard; omega
  set Θ : ℝ → ℝ := fun ω => (q.roots.map (fun r => arg ((ω : ℂ) * I - r))).sum with hΘ
  set N : ℝ → ℝ := fun ω => (q.roots.map (fun r => ‖(ω : ℂ) * I - r‖)).prod with hN
  have hNpos : ∀ ω, 0 < N ω := by
    intro ω
    apply Multiset.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hre : 0 < ((ω : ℂ) * I - r).re := by
      have := hroots r hr; simp; linarith
    exact norm_pos_iff.2 (fun h0 => by rw [h0] at hre; simp at hre)
  have hform : ∀ ω : ℝ, aeval ((ω : ℂ) * I) p =
      q.leadingCoeff * ((N ω : ℂ) * exp ((Θ ω : ℂ) * I)) := by
    intro ω
    rw [haev, prod_polar]
  have h0 : aeval ((0 : ℝ) * I : ℂ) p = (p.coeff 0 : ℂ) := by
    simp only [Complex.ofReal_zero, zero_mul]
    exact (coeff_zero_eq_aeval_zero' p).symm
  refine ⟨fun ω => Θ ω - Θ 0, fun ω => N ω / N 0, hc.sub continuous_const,
    fun x y hxy => by have := hm hne hxy; simp only [hΘ] at this ⊢; linarith,
    fun ω => div_pos (hNpos ω) (hNpos 0), by simp, fun ω => ?_⟩
  rw [hform ω]
  have e0 := hform 0
  rw [h0] at e0
  have hN0 : (N 0 : ℂ) ≠ 0 := by exact_mod_cast (hNpos 0).ne'
  rw [e0]
  push_cast
  rw [sub_mul, exp_sub]
  field_simp

end TuriMath.KharitonovTheorem.Phase
