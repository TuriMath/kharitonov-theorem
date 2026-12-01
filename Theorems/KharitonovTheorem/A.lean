import Mathlib

/-!
# Kharitonov's theorem — statement A (Noether)

Source: Wikipedia, "Kharitonov's theorem" (Definition, Theorem, lead paragraph);
V. L. Kharitonov, Differentsialnye uravneniya 14 (1978), 2086–2088.
-/

namespace TuriMath.KharitonovTheorem.A

open Polynomial

/-- "stable (i.e. if all roots have negative real parts)": every complex root of the real
polynomial `p` has strictly negative real part. -/
def IsStable (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, aeval z p = 0 → z.re < 0

/-- The interval polynomial: all real polynomials `a₀ + a₁ s + ⋯ + aₙ sⁿ` (degree at most `n`)
with `l i ≤ aᵢ ≤ u i` for `i = 0, …, n`. -/
def family (n : ℕ) (l u : ℕ → ℝ) : Set ℝ[X] :=
  {p | p.natDegree ≤ n ∧ ∀ i ≤ n, l i ≤ p.coeff i ∧ p.coeff i ≤ u i}

/-- `k₁ = l₀ + l₁s + u₂s² + u₃s³ + l₄s⁴ + ⋯` (pattern `l, l, u, u` with period 4), up to degree `n`. -/
noncomputable def k₁ (n : ℕ) (l u : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (if i % 4 = 0 ∨ i % 4 = 1 then l i else u i) * X ^ i

/-- `k₂ = u₀ + u₁s + l₂s² + l₃s³ + u₄s⁴ + ⋯` (pattern `u, u, l, l` with period 4), up to degree `n`. -/
noncomputable def k₂ (n : ℕ) (l u : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (if i % 4 = 0 ∨ i % 4 = 1 then u i else l i) * X ^ i

/-- `k₃ = l₀ + u₁s + u₂s² + l₃s³ + l₄s⁴ + ⋯` (pattern `l, u, u, l` with period 4), up to degree `n`. -/
noncomputable def k₃ (n : ℕ) (l u : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (if i % 4 = 0 ∨ i % 4 = 3 then l i else u i) * X ^ i

/-- `k₄ = u₀ + l₁s + l₂s² + u₃s³ + u₄s⁴ + ⋯` (pattern `u, l, l, u` with period 4), up to degree `n`. -/
noncomputable def k₄ (n : ℕ) (l u : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (if i % 4 = 0 ∨ i % 4 = 3 then u i else l i) * X ^ i

/-- **Kharitonov's theorem.**

Source → Lean, one line each:
* "aᵢ ∈ R", "lᵢ ≤ aᵢ ≤ uᵢ": `l u : ℕ → ℝ`; only indices `0 … n` are used (values past `n` are
  ignored). ℕ-indexed rather than `Fin (n+1)` for simpler indexing; nothing is lost.
* "a₀ + a₁s + ⋯ + aₙsⁿ", `n` fixed: `n : ℕ`, any `n` (including `0`), no restriction.
* "specified intervals lᵢ ≤ aᵢ ≤ uᵢ": the intervals are nonempty, `∀ i ≤ n, l i ≤ u i`.
* "0 ∉ [lₙ, uₙ]": `0 ∉ Set.Icc (l n) (u n)`; no sign assumed on `lₙ`, no positivity of coefficients.
* "the family of all polynomials …": `family n l u` (real polynomials of degree ≤ n, coefficients in
  the boxes; since `0 ∉ [lₙ, uₙ]` every member has degree exactly `n`).
* "An interval polynomial is stable (i.e. all members of the family are stable)":
  `∀ p ∈ family n l u, IsStable p`.
* "stable (all roots have negative real parts)": `IsStable p` := every `z : ℂ` with `p(z) = 0`
  has `z.re < 0`.
* "if and only if the four Kharitonov polynomials k₁ … k₄ are stable": `↔` with the conjunction of
  `IsStable (kⱼ n l u)`, `kⱼ` as defined above (each stops at degree `n`).
-/
def Statement : Prop :=
  ∀ (n : ℕ) (l u : ℕ → ℝ),
    (∀ i ≤ n, l i ≤ u i) →
    (0 : ℝ) ∉ Set.Icc (l n) (u n) →
    ((∀ p ∈ family n l u, IsStable p) ↔
      (IsStable (k₁ n l u) ∧ IsStable (k₂ n l u) ∧ IsStable (k₃ n l u) ∧ IsStable (k₄ n l u)))

/-! ## Sanity section

Hypotheses: `∀ i ≤ n, l i ≤ u i` and `0 ∉ [l n, u n]`. They hold together, e.g. for
`n = 2`, `l = 1`, `u = 2`; and then the family is nonempty. -/

example : ∃ (n : ℕ) (l u : ℕ → ℝ), (∀ i ≤ n, l i ≤ u i) ∧ (0 : ℝ) ∉ Set.Icc (l n) (u n) :=
  ⟨2, fun _ => 1, fun _ => 2, fun _ _ => by norm_num, by simp⟩

/-- With a negative leading interval the hypotheses also hold (no sign is assumed). -/
example : ∃ (n : ℕ) (l u : ℕ → ℝ), (∀ i ≤ n, l i ≤ u i) ∧ (0 : ℝ) ∉ Set.Icc (l n) (u n) :=
  ⟨1, fun _ => -2, fun _ => -1, fun _ _ => by norm_num, by simp⟩

/-- Under the sample hypotheses the family is nonempty: `1 + s + s²` is a member. -/
example : (1 + X + X ^ 2 : ℝ[X]) ∈ family 2 (fun _ => 1) (fun _ => 2) := by
  refine ⟨?_, ?_⟩
  · compute_degree!
  · intro i hi
    interval_cases i <;> simp [coeff_X, coeff_one, coeff_X_pow]

/-- Definitions check: `k₁` for `n = 3` has coefficients `l₀, l₁, u₂, u₃`. -/
example (l u : ℕ → ℝ) :
    k₁ 3 l u = C (l 0) + C (l 1) * X + C (u 2) * X ^ 2 + C (u 3) * X ^ 3 := by
  simp [k₁, Finset.sum_range_succ]

/-- `k₄` for `n = 3` has coefficients `u₀, l₁, l₂, u₃`. -/
example (l u : ℕ → ℝ) :
    k₄ 3 l u = C (u 0) + C (l 1) * X + C (l 2) * X ^ 2 + C (u 3) * X ^ 3 := by
  simp [k₄, Finset.sum_range_succ]

end TuriMath.KharitonovTheorem.A
