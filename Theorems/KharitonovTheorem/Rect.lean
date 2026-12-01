import Mathlib

/-!
# Kharitonov: the rectangle lemma (Euler)

Pure real analysis. Four corner points `P₁ = (a,c)`, `P₃ = (a,d)`, `P₂ = (b,d)`, `P₄ = (b,c)` of a
rectangle, each written in polar form with a continuous strictly increasing angle, all four angles
starting equal. Then the rectangle never contains `0`.
-/

namespace TuriMath.KharitonovTheorem.Rect

open Real Filter Topology

/-- Two angle functions, strictly increasing and continuous, with `ρ cos φ = σ cos ψ` everywhere,
cannot differ by exactly `π` at some point. -/
lemma same_cos {φ ψ ρ σ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφm : StrictMono φ) (hψm : StrictMono ψ) (hρ : ∀ x, 0 < ρ x) (hσ : ∀ x, 0 < σ x)
    (h : ∀ x, ρ x * cos (φ x) = σ x * cos (ψ x)) (x0 : ℝ) (hx : ψ x0 = φ x0 + π) : False := by
  set t := φ x0 with ht
  have hc : cos t = 0 := by
    have h0 := h x0
    rw [hx, cos_add_pi] at h0
    have := hρ x0
    have := hσ x0
    nlinarith [cos_add_pi t]
  have hs : sin t ^ 2 = 1 := by
    have := sin_sq_add_cos_sq t
    rw [hc] at this; linarith
  have e1 : ∀ᶠ x in 𝓝[<] x0, x < x0 := self_mem_nhdsWithin
  have e2 : ∀ᶠ x in 𝓝[<] x0, t - π < φ x :=
    nhdsWithin_le_nhds ((hφ.continuousAt.eventually (lt_mem_nhds (by linarith [pi_pos] :
      t - π < φ x0))))
  have e3 : ∀ᶠ x in 𝓝[<] x0, t < ψ x :=
    nhdsWithin_le_nhds ((hψ.continuousAt.eventually (lt_mem_nhds (by linarith [pi_pos] :
      t < ψ x0))))
  obtain ⟨x, hx1, hx2, hx3⟩ := (e1.and (e2.and e3)).exists
  have a1 : φ x < t := hφm hx1
  have a2 : ψ x < t + π := by rw [← hx]; exact hψm hx1
  have c1 : cos (φ x) = - (sin (φ x - t) * sin t) := by
    have : φ x = (φ x - t) + t := by ring
    conv_lhs => rw [this, cos_add, hc]
    ring
  have c2 : cos (ψ x) = - (sin (ψ x - t) * sin t) := by
    have : ψ x = (ψ x - t) + t := by ring
    conv_lhs => rw [this, cos_add, hc]
    ring
  have s1 : sin (φ x - t) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have s2 : 0 < sin (ψ x - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have prod : cos (φ x) * cos (ψ x) = sin (φ x - t) * sin (ψ x - t) * sin t ^ 2 := by
    rw [c1, c2]; ring
  rw [hs] at prod
  have hneg : cos (φ x) * cos (ψ x) < 0 := by rw [prod]; nlinarith
  have hx' := h x
  have : σ x * (cos (φ x) * cos (ψ x)) = ρ x * cos (φ x) ^ 2 := by
    calc σ x * (cos (φ x) * cos (ψ x)) = cos (φ x) * (σ x * cos (ψ x)) := by ring
      _ = cos (φ x) * (ρ x * cos (φ x)) := by rw [← hx']
      _ = _ := by ring
  have := hσ x
  have := hρ x
  nlinarith [sq_nonneg (cos (φ x))]

/-- Gap `< π` for all times: two angle functions sharing `ρ cos φ`, equal at `0`. -/
lemma gap_lt_cos {φ ψ ρ σ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφm : StrictMono φ) (hψm : StrictMono ψ) (hρ : ∀ x, 0 < ρ x) (hσ : ∀ x, 0 < σ x)
    (h : ∀ x, ρ x * cos (φ x) = σ x * cos (ψ x)) (h0 : φ 0 = ψ 0) (x : ℝ) (hx : 0 ≤ x) :
    |ψ x - φ x| < π := by
  by_contra hcon
  rw [not_lt] at hcon
  have hg : ContinuousOn (fun y => |ψ y - φ y|) (Set.Icc 0 x) :=
    (continuous_abs.comp (hψ.sub hφ)).continuousOn
  have hmem : π ∈ Set.Icc ((fun y => |ψ y - φ y|) 0) ((fun y => |ψ y - φ y|) x) :=
    ⟨by simp [h0]; exact pi_pos.le, hcon⟩
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc hx hg hmem
  simp only at hy
  rcases abs_eq_abs.mp (hy.trans (abs_of_pos pi_pos).symm) with h1 | h1
  · exact same_cos hφ hψ hφm hψm hρ hσ h y (by linarith)
  · exact same_cos hψ hφ hψm hφm hσ hρ (fun z => (h z).symm) y (by linarith)

/-- Same, sharing `ρ sin φ`. -/
lemma gap_lt_sin {φ ψ ρ σ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφm : StrictMono φ) (hψm : StrictMono ψ) (hρ : ∀ x, 0 < ρ x) (hσ : ∀ x, 0 < σ x)
    (h : ∀ x, ρ x * sin (φ x) = σ x * sin (ψ x)) (h0 : φ 0 = ψ 0) (x : ℝ) (hx : 0 ≤ x) :
    |ψ x - φ x| < π := by
  have := gap_lt_cos (φ := fun y => φ y - π / 2) (ψ := fun y => ψ y - π / 2) (ρ := ρ) (σ := σ)
    (hφ.sub continuous_const) (hψ.sub continuous_const)
    (fun u v huv => by simpa using hφm huv) (fun u v huv => by simpa using hψm huv) hρ hσ
    (fun y => by simpa [cos_sub_pi_div_two] using h y) (by simp [h0]) x hx
  simpa using this

lemma le_zero_of_sin {g : ℝ} (hg : |g| < π) (hs : sin g ≤ 0) : g ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have := sin_pos_of_pos_of_lt_pi h (lt_of_le_of_lt (le_abs_self g) hg)
  linarith

/-- The rectangle `[a,b] × [c,d]` (corners `(a,c) (a,d) (b,d) (b,c)` in polar form with strictly
increasing continuous angles, all equal at `0`) never contains `0`. -/
lemma rect {φ₁ φ₂ φ₃ φ₄ ρ₁ ρ₂ ρ₃ ρ₄ a b c d : ℝ → ℝ}
    (c₁ : Continuous φ₁) (c₂ : Continuous φ₂) (c₃ : Continuous φ₃) (c₄ : Continuous φ₄)
    (m₁ : StrictMono φ₁) (m₂ : StrictMono φ₂) (m₃ : StrictMono φ₃) (m₄ : StrictMono φ₄)
    (p₁ : ∀ x, 0 < ρ₁ x) (p₂ : ∀ x, 0 < ρ₂ x) (p₃ : ∀ x, 0 < ρ₃ x) (p₄ : ∀ x, 0 < ρ₄ x)
    (h1x : ∀ x, ρ₁ x * cos (φ₁ x) = a x) (h1y : ∀ x, ρ₁ x * sin (φ₁ x) = c x)
    (h3x : ∀ x, ρ₃ x * cos (φ₃ x) = a x) (h3y : ∀ x, ρ₃ x * sin (φ₃ x) = d x)
    (h2x : ∀ x, ρ₂ x * cos (φ₂ x) = b x) (h2y : ∀ x, ρ₂ x * sin (φ₂ x) = d x)
    (h4x : ∀ x, ρ₄ x * cos (φ₄ x) = b x) (h4y : ∀ x, ρ₄ x * sin (φ₄ x) = c x)
    (e3 : φ₁ 0 = φ₃ 0) (e2 : φ₃ 0 = φ₂ 0) (e4 : φ₂ 0 = φ₄ 0)
    (x : ℝ) (hx : 0 ≤ x) (hab : a x ≤ b x) (hcd : c x ≤ d x)
    (ha : a x ≤ 0) (hb : 0 ≤ b x) (hc : c x ≤ 0) (hd : 0 ≤ d x) : False := by
  have g31 := gap_lt_cos c₁ c₃ m₁ m₃ p₁ p₃ (fun y => (h1x y).trans (h3x y).symm) e3 x hx
  have g23 := gap_lt_sin c₃ c₂ m₃ m₂ p₃ p₂ (fun y => (h3y y).trans (h2y y).symm) e2 x hx
  have g42 := gap_lt_cos c₂ c₄ m₂ m₄ p₂ p₄ (fun y => (h2x y).trans (h4x y).symm) e4 x hx
  have g14 := gap_lt_sin c₄ c₁ m₄ m₁ p₄ p₁ (fun y => (h4y y).trans (h1y y).symm)
    (by linarith) x hx
  have x1x := h1x x; have x1y := h1y x; have x2x := h2x x; have x2y := h2y x
  have x3x := h3x x; have x3y := h3y x; have x4x := h4x x; have x4y := h4y x
  have q1 := p₁ x; have q2 := p₂ x; have q3 := p₃ x; have q4 := p₄ x
  have cr : ∀ (r r' u v : ℝ), r * r' * sin (v - u) =
      (r' * sin v) * (r * cos u) - (r' * cos v) * (r * sin u) := by
    intro r r' u v; rw [sin_sub]; ring
  have s31 : sin (φ₃ x - φ₁ x) ≤ 0 := by
    have := cr (ρ₁ x) (ρ₃ x) (φ₁ x) (φ₃ x)
    rw [x1x, x1y, x3x, x3y] at this
    by_contra hh; rw [not_le] at hh
    nlinarith [mul_pos q1 q3, mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hcd)]
  have s23 : sin (φ₂ x - φ₃ x) ≤ 0 := by
    have := cr (ρ₃ x) (ρ₂ x) (φ₃ x) (φ₂ x)
    rw [x3x, x3y, x2x, x2y] at this
    by_contra hh; rw [not_le] at hh
    nlinarith [mul_pos q3 q2, mul_nonneg hd (sub_nonneg.2 hab)]
  have s42 : sin (φ₄ x - φ₂ x) ≤ 0 := by
    have := cr (ρ₂ x) (ρ₄ x) (φ₂ x) (φ₄ x)
    rw [x2x, x2y, x4x, x4y] at this
    by_contra hh; rw [not_le] at hh
    nlinarith [mul_pos q2 q4, mul_nonneg hb (sub_nonneg.2 hcd)]
  have s14 : sin (φ₁ x - φ₄ x) ≤ 0 := by
    have := cr (ρ₄ x) (ρ₁ x) (φ₄ x) (φ₁ x)
    rw [x4x, x4y, x1x, x1y] at this
    by_contra hh; rw [not_le] at hh
    nlinarith [mul_pos q4 q1, mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hab)]
  have l31 := le_zero_of_sin g31 s31
  have l23 := le_zero_of_sin g23 s23
  have l42 := le_zero_of_sin g42 s42
  have l14 := le_zero_of_sin g14 s14
  have f13 : φ₃ x = φ₁ x := by linarith
  have f32 : φ₂ x = φ₃ x := by linarith
  have f24 : φ₄ x = φ₂ x := by linarith
  rw [f13] at x3x x3y
  rw [f32, f13] at x2x x2y
  have hcos : cos (φ₁ x) = 0 := by
    have h1 : ρ₁ x * cos (φ₁ x) ≤ 0 := by rw [x1x]; exact ha
    have h2 : 0 ≤ ρ₂ x * cos (φ₁ x) := by rw [x2x]; exact hb
    have k1 : cos (φ₁ x) ≤ 0 := by
      by_contra h; have := mul_pos q1 (not_le.1 h); linarith
    have k2 : 0 ≤ cos (φ₁ x) := by
      by_contra h; have := mul_neg_of_pos_of_neg q2 (not_le.1 h); linarith
    exact le_antisymm k1 k2
  have hsin : sin (φ₁ x) = 0 := by
    have h1 : ρ₁ x * sin (φ₁ x) ≤ 0 := by rw [x1y]; exact hc
    have h2 : 0 ≤ ρ₂ x * sin (φ₁ x) := by rw [x2y]; exact hd
    have k1 : sin (φ₁ x) ≤ 0 := by
      by_contra h; have := mul_pos q1 (not_le.1 h); linarith
    have k2 : 0 ≤ sin (φ₁ x) := by
      by_contra h; have := mul_neg_of_pos_of_neg q2 (not_le.1 h); linarith
    exact le_antisymm k1 k2
  have := sin_sq_add_cos_sq (φ₁ x)
  rw [hcos, hsin] at this
  norm_num at this

end TuriMath.KharitonovTheorem.Rect
