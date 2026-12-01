import Mathlib
import Theorems.KharitonovTheorem.A
import Theorems.KharitonovTheorem.B

/-!
# Kharitonov's theorem — A ↔ B (Euler)

Dictionary: a coefficient function `a : ℕ → ℝ` (B) corresponds to the polynomial
`toPoly n a = ∑_{i ≤ n} C (a i) X^i` (A). Then B's `eval` is A's `aeval`, B's `Stable` is A's
`IsStable`, B's `InFamily` is membership in A's `family`, and each `B.kⱼ` is `A.kⱼ` by definition.
The equivalence is proved by transporting the hypothesis along this dictionary, never by proving
either statement.
-/

namespace TuriMath.KharitonovTheorem.Equiv

open Polynomial

/-- The polynomial with coefficients `a 0, …, a n`. -/
noncomputable def toPoly (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i

lemma aeval_toPoly (n : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    aeval z (toPoly n a) = B.eval n a z := by
  simp [toPoly, B.eval, map_sum]

lemma coeff_toPoly (n : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    (toPoly n a).coeff i = if i ≤ n then a i else 0 := by
  simp [toPoly, Polynomial.coeff_sum, coeff_C_mul, coeff_X_pow]

lemma natDegree_toPoly (n : ℕ) (a : ℕ → ℝ) : (toPoly n a).natDegree ≤ n := by
  unfold toPoly
  refine (natDegree_sum_le_of_forall_le _ _ (n := n) fun i hi => ?_)
  have := Finset.mem_range.mp hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma toPoly_coeff (n : ℕ) (p : ℝ[X]) (h : p.natDegree ≤ n) : toPoly n p.coeff = p := by
  ext i
  rw [coeff_toPoly]
  split_ifs with hi
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma stable_iff (n : ℕ) (a : ℕ → ℝ) : A.IsStable (toPoly n a) ↔ B.Stable n a := by
  simp only [A.IsStable, B.Stable, aeval_toPoly]

lemma family_iff (n : ℕ) (l u : ℕ → ℝ) :
    (∀ p ∈ A.family n l u, A.IsStable p) ↔ (∀ a : ℕ → ℝ, B.InFamily n l u a → B.Stable n a) := by
  constructor
  · intro h a ha
    rw [← stable_iff]
    refine h _ ⟨natDegree_toPoly n a, fun i hi => ?_⟩
    rw [coeff_toPoly, if_pos hi]
    exact ha i hi
  · intro h p hp
    have := h p.coeff (fun i hi => hp.2 i hi)
    rw [← toPoly_coeff n p hp.1]
    exact (stable_iff n _).2 this

lemma k₁_eq (n : ℕ) (l u : ℕ → ℝ) : A.k₁ n l u = toPoly n (B.k₁ l u) := rfl
lemma k₂_eq (n : ℕ) (l u : ℕ → ℝ) : A.k₂ n l u = toPoly n (B.k₂ l u) := rfl
lemma k₃_eq (n : ℕ) (l u : ℕ → ℝ) : A.k₃ n l u = toPoly n (B.k₃ l u) := rfl
lemma k₄_eq (n : ℕ) (l u : ℕ → ℝ) : A.k₄ n l u = toPoly n (B.k₄ l u) := rfl

lemma kh_iff (n : ℕ) (l u : ℕ → ℝ) :
    (A.IsStable (A.k₁ n l u) ∧ A.IsStable (A.k₂ n l u) ∧ A.IsStable (A.k₃ n l u) ∧
        A.IsStable (A.k₄ n l u)) ↔
      (B.Stable n (B.k₁ l u) ∧ B.Stable n (B.k₂ l u) ∧ B.Stable n (B.k₃ l u) ∧
        B.Stable n (B.k₄ l u)) := by
  rw [k₁_eq, k₂_eq, k₃_eq, k₄_eq, stable_iff, stable_iff, stable_iff, stable_iff]

end TuriMath.KharitonovTheorem.Equiv

namespace TuriMath.KharitonovTheorem

open Equiv in
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n l u hlu hn
    rw [← family_iff, ← kh_iff]
    exact hA n l u hlu hn
  · intro hB n l u hlu hn
    rw [family_iff, kh_iff]
    exact hB n l u hlu hn

end TuriMath.KharitonovTheorem
