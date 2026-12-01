import Mathlib
import Theorems.KharitonovTheorem.B
import Theorems.KharitonovTheorem.Equiv

/-!
# Kharitonov: stability is locally constant away from the imaginary axis (Euler)

Coefficient vectors `b : ℕ → ℝ` (degree `n`, leading coefficient nonzero). Stability is open, and,
when `b` has no root on the imaginary axis, so is instability.
-/

namespace TuriMath.KharitonovTheorem.Loc

open Complex Metric

lemma eval_diff (n : ℕ) (b b' : ℕ → ℝ) (δ R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i ≤ n, |b' i - b i| < δ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖B.eval n b' z - B.eval n b z‖ ≤ δ * ∑ i ∈ Finset.range (n + 1), R ^ i := by
  unfold B.eval
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← sub_mul, norm_mul, norm_pow]
  have h1 : ‖((b' i : ℂ) - (b i : ℂ))‖ ≤ δ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (h i hi').le
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    ((abs_nonneg _).trans (h i hi').le)

/-- Cauchy bound for the roots. -/
lemma root_bound (n : ℕ) (hn : 0 < n) (b' : ℕ → ℝ) (c M : ℝ) (hc : 0 < c) (hcn : c ≤ |b' n|)
    (hM : ∀ i ≤ n, |b' i| ≤ M) (z : ℂ) (hz : B.eval n b' z = 0) :
    ‖z‖ ≤ 1 + n * M / c := by
  by_contra hcon
  rw [not_le] at hcon
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  set r := ‖z‖ with hr
  have hr1 : 1 < r := by
    have : 0 ≤ (n : ℝ) * M / c := by positivity
    linarith
  have hrpos : 0 < r := by linarith
  -- b'_n z^n = - ∑_{i<n} b'_i z^i
  have hsplit : (b' n : ℂ) * z ^ n = - ∑ i ∈ Finset.range n, (b' i : ℂ) * z ^ i := by
    unfold B.eval at hz
    rw [Finset.sum_range_succ] at hz
    linear_combination hz - 0 + 0
  have h1 : c * r ^ n ≤ ‖(b' n : ℂ) * z ^ n‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcn (by positivity)
  have h2 : ‖∑ i ∈ Finset.range n, (b' i : ℂ) * z ^ i‖ ≤ n * M * r ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range n, ‖(b' i : ℂ) * z ^ i‖
        ≤ ∑ i ∈ Finset.range n, M * r ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < n := Finset.mem_range.1 hi
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hM i hi'.le) (pow_le_pow_right₀ hr1.le (by omega)) (by positivity) hM0
      _ = n * M * r ^ (n - 1) := by simp [Finset.sum_const]; ring
  rw [hsplit, norm_neg] at h1
  have h3 : c * r ^ n ≤ n * M * r ^ (n - 1) := h1.trans h2
  have hrn : r ^ n = r * r ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hrn] at h3
  have hpos : 0 < r ^ (n - 1) := by positivity
  have h4 : c * r ≤ n * M := by
    have : (c * r) * r ^ (n - 1) ≤ (n * M) * r ^ (n - 1) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  have : r ≤ n * M / c := by rw [le_div_iff₀ hc]; linarith
  linarith

lemma continuous_eval (n : ℕ) (b : ℕ → ℝ) : Continuous (fun z : ℂ => B.eval n b z) := by
  unfold B.eval; fun_prop

/-- Stability is open. -/
lemma stable_nhds (n : ℕ) (hn : 0 < n) (b : ℕ → ℝ) (hbn : b n ≠ 0) (hst : B.Stable n b) :
    ∃ δ > 0, ∀ b' : ℕ → ℝ, (∀ i ≤ n, |b' i - b i| < δ) → B.Stable n b' := by
  set c : ℝ := |b n| / 2 with hc
  have hcpos : 0 < c := by have := abs_pos.2 hbn; positivity
  set M : ℝ := ∑ i ∈ Finset.range (n + 1), |b i| + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), |b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set R : ℝ := 1 + n * M / c with hR
  have hR0 : 0 ≤ R := by have : 0 ≤ (n : ℝ) * M / c := by positivity
                         linarith
  set K : Set ℂ := closedBall 0 R ∩ {z | 0 ≤ z.re} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hK0 : (0 : ℂ) ∈ K := ⟨by simpa using hR0, by simp⟩
  obtain ⟨z0, hz0K, hz0⟩ := hKc.exists_isMinOn ⟨0, hK0⟩
    (continuous_norm.comp (continuous_eval n b)).continuousOn
  set m : ℝ := ‖B.eval n b z0‖ with hm
  have hmpos : 0 < m := by
    rw [hm, norm_pos_iff]
    intro h0
    have := hst z0 h0
    exact absurd hz0K.2 (not_le.2 this)
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), R ^ i with hS
  have hRpos : 0 < R := by
    have : 0 ≤ (n : ℝ) * M / c := by positivity
    rw [hR]; linarith
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => by positivity) ⟨0, by simp⟩
  refine ⟨min (min 1 c) (m / (2 * S)), lt_min (lt_min one_pos hcpos) (by positivity), ?_⟩
  intro b' hb' z hz
  by_contra hre
  rw [not_lt] at hre
  have hb'1 : ∀ i ≤ n, |b' i - b i| < 1 := fun i hi =>
    (hb' i hi).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hb'c : ∀ i ≤ n, |b' i - b i| < c := fun i hi =>
    (hb' i hi).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hbm : ∀ i ≤ n, |b' i - b i| < m / (2 * S) := fun i hi =>
    (hb' i hi).trans_le (min_le_right _ _)
  have hcn : c ≤ |b' n| := by
    have := hb'c n le_rfl
    have h2 : |b n| - |b' n| ≤ |b' n - b n| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have : |b n| = 2 * c := by rw [hc]; ring
    linarith
  have hMb : ∀ i ≤ n, |b' i| ≤ M := by
    intro i hi
    have h1 : |b' i| ≤ |b i| + 1 := by
      have := hb'1 i hi
      have h2 : |b' i| - |b i| ≤ |b' i - b i| := abs_sub_abs_le_abs_sub _ _
      linarith
    have h2 : |b i| ≤ ∑ j ∈ Finset.range (n + 1), |b j| :=
      Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith
  have hzR := root_bound n hn b' c M hcpos hcn hMb z hz
  have hzK : z ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hzR, hre⟩
  have h1 : m ≤ ‖B.eval n b z‖ := hz0 hzK
  have h2 := eval_diff n b b' (m / (2 * S)) R hRpos.le hbm z (by simpa using hzR)
  rw [hz, zero_sub, norm_neg] at h2
  have : m / (2 * S) * S = m / 2 := by field_simp
  linarith

lemma differentiable_eval (n : ℕ) (b : ℕ → ℝ) : Differentiable ℂ (fun z : ℂ => B.eval n b z) := by
  unfold B.eval; fun_prop

lemma roots_finite (n : ℕ) (b : ℕ → ℝ) (hbn : b n ≠ 0) :
    {z : ℂ | B.eval n b z = 0}.Finite := by
  have hq : (Polynomial.map (algebraMap ℝ ℂ) (Equiv.toPoly n b)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Equiv.coeff_toPoly, le_refl, if_true] at h1
    exact hbn (by simpa using h1)
  refine (Polynomial.finite_setOfPred_isRoot hq).subset fun z hz => ?_
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, Equiv.aeval_toPoly]
  exact hz

/-- Instability is open, when there is no root on the imaginary axis. -/
lemma unstable_nhds (n : ℕ) (hn : 0 < n) (b : ℕ → ℝ) (hbn : b n ≠ 0)
    (hno : ∀ ω : ℝ, B.eval n b ((ω : ℂ) * I) ≠ 0) (hu : ¬ B.Stable n b) :
    ∃ δ > 0, ∀ b' : ℕ → ℝ, (∀ i ≤ n, |b' i - b i| < δ) → ¬ B.Stable n b' := by
  unfold B.Stable at hu
  push Not at hu
  obtain ⟨z0, hz0, hre0⟩ := hu
  have hε : 0 < z0.re := by
    rcases hre0.eq_or_lt with h | h
    · exfalso
      apply hno z0.im
      have : z0 = (z0.im : ℂ) * I := by
        apply Complex.ext <;> simp [← h]
      rw [← this]; exact hz0
    · exact h
  set ε := z0.re
  have hfin : ((fun z : ℂ => ‖z - z0‖) '' ({z : ℂ | B.eval n b z = 0} \ {z0})).Finite :=
    ((roots_finite n b hbn).sdiff).image _
  obtain ⟨r, ⟨hr0, hrε⟩, hrD⟩ := ((Set.Ioo_infinite hε).sdiff hfin).nonempty
  have hrpos : 0 < r := hr0
  obtain ⟨z1, hz1, hmin⟩ := (isCompact_sphere z0 r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hrpos.le)
    (continuous_norm.comp (continuous_eval n b)).continuousOn
  set m : ℝ := ‖B.eval n b z1‖ with hm
  have hmpos : 0 < m := by
    rw [hm, norm_pos_iff]
    intro h0
    apply hrD
    refine ⟨z1, ⟨h0, ?_⟩, ?_⟩
    · intro h; rw [Set.mem_singleton_iff] at h
      rw [h, mem_sphere, dist_self] at hz1; linarith
    · simpa [mem_sphere, dist_eq_norm] using hz1
  set R : ℝ := ‖z0‖ + r with hR
  have hRpos : 0 < R := by have := norm_nonneg z0; linarith
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), R ^ i with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => by positivity) ⟨0, by simp⟩
  refine ⟨m / (4 * S), by positivity, ?_⟩
  intro b' hb' hst
  have hbm : ∀ i ≤ n, |b' i - b i| < m / (4 * S) := hb'
  have hdiff : ∀ z : ℂ, ‖z - z0‖ ≤ r → ‖B.eval n b' z - B.eval n b z‖ ≤ m / 4 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' z z0
      have := norm_sub_norm_le z z0
      linarith
    have := eval_diff n b b' (m / (4 * S)) R hRpos.le hbm z hzR
    have e : m / (4 * S) * S = m / 4 := by field_simp
    linarith
  have hnz : ∀ z ∈ closedBall z0 r, B.eval n b' z ≠ 0 := by
    intro z hz h0
    have := hst z h0
    have h1 : |z.re - z0.re| ≤ ‖z - z0‖ := by
      have := Complex.abs_re_le_norm (z - z0); simpa using this
    rw [mem_closedBall, dist_eq_norm] at hz
    have := (abs_le.1 (h1.trans hz)).1
    linarith
  have hdc : DiffContOnCl ℂ (fun z => (B.eval n b' z)⁻¹) (ball z0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z0 hrpos.ne']
    exact DifferentiableOn.inv (differentiable_eval n b').differentiableOn hnz
  have hC : ∀ z ∈ frontier (ball z0 r), ‖(B.eval n b' z)⁻¹‖ ≤ 4 / (3 * m) := by
    intro z hz
    rw [frontier_ball z0 hrpos.ne'] at hz
    have h1 : m ≤ ‖B.eval n b z‖ := hmin hz
    have h2 := hdiff z (by simpa [mem_sphere, dist_eq_norm] using hz.le)
    have h3 : 3 * m / 4 ≤ ‖B.eval n b' z‖ := by
      have := norm_sub_norm_le (B.eval n b z) (B.eval n b' z)
      rw [norm_sub_rev] at this
      linarith
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hdc hC
    (subset_closure (mem_ball_self hrpos) : z0 ∈ closure (ball z0 r))
  have h4 := hdiff z0 (by simp; exact hrpos.le)
  rw [hz0, sub_zero] at h4
  rw [norm_inv] at this
  have hpos : 0 < ‖B.eval n b' z0‖ := norm_pos_iff.2 (hnz z0 (mem_closedBall_self hrpos.le))
  rw [inv_le_comm₀ hpos (by positivity)] at this
  rw [inv_div] at this
  linarith

/-- The straight path of coefficient vectors. -/
def path (a b : ℕ → ℝ) (t : ℝ) : ℕ → ℝ := fun i => (1 - t) * a i + t * b i

/-- Zero exclusion along a path of degree-`n` polynomials transports stability from one end to the
other. -/
theorem stable_of_path (n : ℕ) (hn : 0 < n) (a b : ℕ → ℝ)
    (hlead : ∀ t ∈ Set.Icc (0 : ℝ) 1, path a b t n ≠ 0)
    (hno : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ, B.eval n (path a b t) ((ω : ℂ) * I) ≠ 0)
    (ha : B.Stable n a) : B.Stable n b := by
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  set K : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), |b i - a i| with hK
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), |b i - a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hK]; linarith
  have hKb : ∀ i ≤ n, |b i - a i| ≤ K := by
    intro i hi
    have : |b i - a i| ≤ ∑ j ∈ Finset.range (n + 1), |b j - a j| :=
      Finset.single_le_sum (f := fun j => |b j - a j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [hK]; linarith
  have hloc : IsLocallyConstant (fun x : Set.Icc (0 : ℝ) 1 => B.Stable n (path a b x)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have key : ∀ δ > 0, ∀ᶠ y : Set.Icc (0 : ℝ) 1 in nhds x,
        ∀ i ≤ n, |path a b y i - path a b x i| < δ := by
      intro δ hδ
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ / K, by positivity, fun y hy => fun i hi => ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq] at hy
      have : path a b y i - path a b x i = (y - x) * (b i - a i) := by simp only [path]; ring
      rw [this, abs_mul]
      calc |(y : ℝ) - x| * |b i - a i| ≤ |(y : ℝ) - x| * K :=
            mul_le_mul_of_nonneg_left (hKb i hi) (abs_nonneg _)
        _ < δ / K * K := mul_lt_mul_of_pos_right hy hKpos
        _ = δ := by field_simp
    by_cases hx : B.Stable n (path a b x)
    · obtain ⟨δ, hδ, h⟩ := stable_nhds n hn _ (hlead x x.2) hx
      filter_upwards [key δ hδ] with y hy
      exact propext ⟨fun _ => hx, fun _ => h _ hy⟩
    · obtain ⟨δ, hδ, h⟩ := unstable_nhds n hn _ (hlead x x.2) (hno x x.2) hx
      filter_upwards [key δ hδ] with y hy
      exact propext ⟨fun hy' => absurd hy' (h _ hy), fun hy' => absurd hy' hx⟩
  have := hloc.apply_eq_of_preconnectedSpace (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) ⟨1, by simp⟩
  have e0 : path a b 0 = a := by funext i; simp [path]
  have e1 : path a b 1 = b := by funext i; simp [path]
  simp only [e0, e1] at this
  exact this ▸ ha

end TuriMath.KharitonovTheorem.Loc
