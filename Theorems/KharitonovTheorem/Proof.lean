import Mathlib
import Theorems.KharitonovTheorem.A
import Theorems.KharitonovTheorem.B
import Theorems.KharitonovTheorem.Equiv
import Theorems.KharitonovTheorem.Core
import Theorems.KharitonovTheorem.Loc

/-!
# Kharitonov's theorem — proof (Euler)

Route (classical zero-exclusion proof):
1. `Phase`: a Hurwitz-stable real polynomial has a continuous strictly increasing phase along `iℝ`.
2. `Rect`: four such phases at the corners of a rectangle, equal at `0`, keep `0` out of the
   rectangle (first-contact argument with the sign of `cos` / `sin`).
3. `Core`: the value set of the interval family at `iω` lies in the rectangle spanned by the four
   Kharitonov polynomials, so no member vanishes on the imaginary axis.
4. `Loc`: stability is open, and instability is open away from the imaginary axis
   (maximum modulus); connectedness of the segment from `k₁` to a member finishes.
The statement `A.Statement` is then obtained from the `B` form through the locked equivalence.
-/

namespace TuriMath.KharitonovTheorem

open Complex

theorem mem_family_k (n : ℕ) (l u : ℕ → ℝ) (h : ∀ i ≤ n, l i ≤ u i) :
    B.InFamily n l u (B.k₁ l u) ∧ B.InFamily n l u (B.k₂ l u) ∧
    B.InFamily n l u (B.k₃ l u) ∧ B.InFamily n l u (B.k₄ l u) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp only [B.k₁, B.k₂, B.k₃, B.k₄] <;> split_ifs <;>
    exact ⟨by linarith [h i hi], by linarith [h i hi]⟩

theorem main_B : B.Statement := by
  intro n l u hlu hn
  constructor
  · intro h
    obtain ⟨m1, m2, m3, m4⟩ := mem_family_k n l u hlu
    exact ⟨h _ m1, h _ m2, h _ m3, h _ m4⟩
  · rintro ⟨s1, s2, s3, s4⟩ a ha
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · intro z hz
      exfalso
      have h0 := ha 0 le_rfl
      have : B.eval 0 a z = (a 0 : ℂ) := by simp [B.eval]
      rw [this] at hz
      apply hn
      have : a 0 = 0 := by exact_mod_cast hz
      rw [this] at h0; exact ⟨h0.1, h0.2⟩
    · obtain ⟨m1, -, -, -⟩ := mem_family_k n l u hlu
      refine Loc.stable_of_path n hn1 (B.k₁ l u) a ?_ ?_ s1
      · intro t ht h0
        apply hn
        have hk := m1 n le_rfl
        have han := ha n le_rfl
        simp only [Loc.path] at h0
        have : (1 - t) * B.k₁ l u n + t * a n ∈ Set.Icc (l n) (u n) := by
          obtain ⟨ht0, ht1⟩ := ht
          constructor <;> nlinarith [hk.1, hk.2, han.1, han.2]
        rwa [h0] at this
      · intro t ht ω
        have hmem : B.InFamily n l u (Loc.path (B.k₁ l u) a t) := by
          intro i hi
          obtain ⟨ht0, ht1⟩ := ht
          have hk := m1 i hi
          have hai := ha i hi
          simp only [Loc.path]
          constructor <;> nlinarith [hk.1, hk.2, hai.1, hai.2]
        exact Core.no_imag_root n l u hlu hn s1 s2 s3 s4 _ hmem ω

/-- **Kharitonov's theorem** (statement A). -/
theorem main : A.Statement := equiv.mpr main_B

end TuriMath.KharitonovTheorem
