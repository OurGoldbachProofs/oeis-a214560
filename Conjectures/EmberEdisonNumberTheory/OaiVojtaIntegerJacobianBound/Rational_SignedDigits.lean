import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part099ProbesMain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.SignedDigits

open MvPolynomial Real OAI.NumberTheory.ABC.Rational.Probes

variable {ι : Type*} (len : ι → ℕ)

 
abbrev Vars := Option ((i : ι) × Option (Fin (len i)))

def readDigit (i : ι) : MvPolynomial (Vars len) ℤ :=
  X (some ⟨i, none⟩) * Digits.poly none (fun j => some ⟨i, some j⟩)

lemma degree_readDigit (i : ι) : (readDigit len i).totalDegree ≤ 1 + len i :=
  (totalDegree_mul ..).trans (add_le_add (totalDegree_X _).le (Digits.degree ..))

lemma realize (h : ℝ) (m : ι → ℤ) (hm : ∀ i, |(m i : ℝ)| < exp (len i * h)) :
    ∃ z : Vars len → ℤ, (∀ v, |(z v : ℝ)| ≤ exp h + 1) ∧
      ∀ i, eval z (readDigit len i) = m i := by
  have hnat (i) : ((m i).natAbs : ℝ) < exp (len i * h) := by simpa using hm i
  choose c hc using fun i => Digits.write (σ := Vars len) none (fun j => some ⟨i, some j⟩) (hnat i)
  let z : Vars len → ℤ
    | none => Digits.base h
    | some ⟨i, none⟩ => (m i).sign
    | some ⟨i, some j⟩ => (c i j).val
  refine ⟨z, ?_, fun i => ?_⟩
  · rintro (_ | ⟨i, _ | j⟩)
    · simpa [z] using Digits.base_le h
    · refine le_trans (b := 1) ?_ (le_add_of_nonneg_left (exp_pos h).le)
      rcases Int.sign_trichotomy (m i) with hl | hl | hl <;> simp [z, hl]
    · simpa [z] using (Nat.cast_le.mpr (c i j).isLt.le).trans (Digits.base_le h)
  · rw [readDigit, map_mul, eval_X, hc i z rfl (fun _ => rfl)]
    exact Int.sign_mul_natAbs _

end OAI.NumberTheory.ABC.Rational.SignedDigits
