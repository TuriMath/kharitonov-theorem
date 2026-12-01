import Mathlib

/-!
# Kharitonov's theorem — statement B (Gauss, blind to A)

Elementary phrasing: a degree-`n` real polynomial is a coefficient function `a : ℕ → ℝ`, of which only
`a 0, …, a n` are used, evaluated at a complex point as the finite sum `∑_{i=0}^{n} a i * z ^ i`.
No `Polynomial` type, no `roots` multiset: "stable" is said directly about the zeros of that sum.

Source quote (Wikipedia, "Kharitonov's theorem") mapped to Lean, one line each:

* "p(s) = a₀ + a₁s¹ + … + aₙsⁿ"                → `eval n a z = ∑ i ∈ Finset.range (n+1), (a i : ℂ) * z ^ i`
* "each coefficient aᵢ ∈ R"                     → `a : ℕ → ℝ` (only indices `0 … n` enter `eval n a`)
* "specified intervals lᵢ ≤ aᵢ ≤ uᵢ"            → `l u : ℕ → ℝ` with `hlu : ∀ i ≤ n, l i ≤ u i` (intervals are nonempty)
* "the family of all polynomials …"             → `InFamily n l u a : ∀ i ≤ n, l i ≤ a i ∧ a i ≤ u i`
* "0 ∉ [lₙ, uₙ]"                                → `hn : 0 ∉ Set.Icc (l n) (u n)`
* "stable (all roots have negative real parts)" → `Stable n a : ∀ z : ℂ, eval n a z = 0 → z.re < 0`
* "interval polynomial is stable (all members)" → `∀ a, InFamily n l u a → Stable n a`
* "k₁ = l₀ + l₁s + u₂s² + u₃s³ + l₄s⁴ + …"      → `k₁ l u i` = `l i` if `i % 4 ∈ {0,1}`, else `u i`
* "k₂ = u₀ + u₁s + l₂s² + l₃s³ + u₄s⁴ + …"      → `k₂ l u i` = `u i` if `i % 4 ∈ {0,1}`, else `l i`
* "k₃ = l₀ + u₁s + u₂s² + l₃s³ + l₄s⁴ + …"      → `k₃ l u i` = `l i` if `i % 4 ∈ {0,3}`, else `u i`
* "k₄ = u₀ + l₁s + l₂s² + u₃s³ + u₄s⁴ + …"      → `k₄ l u i` = `u i` if `i % 4 ∈ {0,3}`, else `l i`
* "⋯" (each kⱼ stops at degree n)               → `Stable n (kⱼ l u)` only reads indices `0 … n`
* "if and only if … are stable"                 → `↔ Stable n (k₁ l u) ∧ … ∧ Stable n (k₄ l u)`
* `n` fixed but arbitrary, sign of `lₙ` free     → `∀ n l u`, no further hypotheses
-/

namespace TuriMath.KharitonovTheorem.B

/-- `a₀ + a₁ z + … + aₙ zⁿ`, the real polynomial with coefficients `a 0, …, a n`, evaluated at `z : ℂ`. -/
noncomputable def eval (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), (a i : ℂ) * z ^ i

/-- Hurwitz stability: every complex zero has strictly negative real part. -/
def Stable (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, eval n a z = 0 → z.re < 0

/-- `a` is a member of the interval polynomial `[l, u]` of degree `n`. -/
def InFamily (n : ℕ) (l u : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, l i ≤ a i ∧ a i ≤ u i

/-- Kharitonov polynomial k₁: pattern l, l, u, u (period 4). -/
def k₁ (l u : ℕ → ℝ) (i : ℕ) : ℝ := if i % 4 = 0 ∨ i % 4 = 1 then l i else u i
/-- Kharitonov polynomial k₂: pattern u, u, l, l (period 4). -/
def k₂ (l u : ℕ → ℝ) (i : ℕ) : ℝ := if i % 4 = 0 ∨ i % 4 = 1 then u i else l i
/-- Kharitonov polynomial k₃: pattern l, u, u, l (period 4). -/
def k₃ (l u : ℕ → ℝ) (i : ℕ) : ℝ := if i % 4 = 0 ∨ i % 4 = 3 then l i else u i
/-- Kharitonov polynomial k₄: pattern u, l, l, u (period 4). -/
def k₄ (l u : ℕ → ℝ) (i : ℕ) : ℝ := if i % 4 = 0 ∨ i % 4 = 3 then u i else l i

/-- **Kharitonov's theorem.** An interval polynomial of degree `n` (nonempty coefficient intervals, `0 ∉ [lₙ, uₙ]`)
has all members stable iff its four Kharitonov polynomials are stable. -/
def Statement : Prop :=
  ∀ (n : ℕ) (l u : ℕ → ℝ),
    (∀ i ≤ n, l i ≤ u i) →
    (0 : ℝ) ∉ Set.Icc (l n) (u n) →
    ((∀ a : ℕ → ℝ, InFamily n l u a → Stable n a) ↔
      (Stable n (k₁ l u) ∧ Stable n (k₂ l u) ∧ Stable n (k₃ l u) ∧ Stable n (k₄ l u)))

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: n = 2, intervals [1, 2] for every coefficient. -/
example : ∃ (n : ℕ) (l u : ℕ → ℝ), (∀ i ≤ n, l i ≤ u i) ∧ (0 : ℝ) ∉ Set.Icc (l n) (u n) := by
  refine ⟨2, fun _ => 1, fun _ => 2, fun _ _ => by norm_num, ?_⟩
  simp

/-- They also hold with a negative leading interval (n = 1, a₁ ∈ [-3, -1]): the sign is not restricted. -/
example : ∃ (n : ℕ) (l u : ℕ → ℝ), (∀ i ≤ n, l i ≤ u i) ∧ (0 : ℝ) ∉ Set.Icc (l n) (u n) ∧ l n < 0 := by
  refine ⟨1, fun _ => -3, fun _ => -1, fun _ _ => by norm_num, ?_, by norm_num⟩
  simp

/-- The family is nonempty whenever the intervals are: `l` itself is a member. -/
example (n : ℕ) (l u : ℕ → ℝ) (h : ∀ i ≤ n, l i ≤ u i) : InFamily n l u l :=
  fun i hi => ⟨le_refl _, h i hi⟩

/-- Each Kharitonov polynomial is a member of the family. -/
example (n : ℕ) (l u : ℕ → ℝ) (h : ∀ i ≤ n, l i ≤ u i) :
    InFamily n l u (k₁ l u) ∧ InFamily n l u (k₂ l u) ∧ InFamily n l u (k₃ l u) ∧ InFamily n l u (k₄ l u) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp only [k₁, k₂, k₃, k₄] <;> split_ifs <;> exact ⟨by linarith [h i hi], by linarith [h i hi]⟩

/-! ## Concrete checks -/

/-- Pattern check, k₁ for indices 0…7 reads l, l, u, u, l, l, u, u (as in the source). -/
example (l u : ℕ → ℝ) :
    (k₁ l u 0, k₁ l u 1, k₁ l u 2, k₁ l u 3, k₁ l u 4, k₁ l u 5, k₁ l u 6, k₁ l u 7)
      = (l 0, l 1, u 2, u 3, l 4, l 5, u 6, u 7) := by
  simp [k₁]

/-- k₂ reads u, u, l, l, u, u. -/
example (l u : ℕ → ℝ) :
    (k₂ l u 0, k₂ l u 1, k₂ l u 2, k₂ l u 3, k₂ l u 4, k₂ l u 5)
      = (u 0, u 1, l 2, l 3, u 4, u 5) := by
  simp [k₂]

/-- k₃ reads l, u, u, l, l, u. -/
example (l u : ℕ → ℝ) :
    (k₃ l u 0, k₃ l u 1, k₃ l u 2, k₃ l u 3, k₃ l u 4, k₃ l u 5)
      = (l 0, u 1, u 2, l 3, l 4, u 5) := by
  simp [k₃]

/-- k₄ reads u, l, l, u, u, l. -/
example (l u : ℕ → ℝ) :
    (k₄ l u 0, k₄ l u 1, k₄ l u 2, k₄ l u 3, k₄ l u 4, k₄ l u 5)
      = (u 0, l 1, l 2, u 3, u 4, l 5) := by
  simp [k₄]

/-- `eval` is the usual polynomial: for n = 2, a = (2, 3, 1) at z = -1 gives 2 - 3 + 1 = 0. -/
example : eval 2 (fun i => if i = 0 then 2 else if i = 1 then 3 else 1) (-1) = 0 := by
  simp [eval, Finset.sum_range_succ]
  norm_num

/-- n = 1: 1 + s is stable (its only root is s = -1, real part -1 < 0). -/
example : Stable 1 (fun _ => 1) := by
  intro z hz
  simp only [eval, Finset.sum_range_succ, Finset.sum_range_zero, Complex.ofReal_one] at hz
  have : z = -1 := by linear_combination hz
  subst this
  norm_num

/-- n = 1: 1 - s is not stable (s = 1 is a root with real part 1 ≥ 0). -/
example : ¬ Stable 1 (fun i => if i = 0 then 1 else -1) := by
  intro h
  have := h 1 (by simp [eval, Finset.sum_range_succ])
  norm_num at this

/-- `Stable` is not vacuous for the zero polynomial: all-zero coefficients are not stable (every z is a root). -/
example (n : ℕ) : ¬ Stable n (fun _ => 0) := by
  intro h
  have := h 1 (by simp [eval])
  norm_num at this

end TuriMath.KharitonovTheorem.B
