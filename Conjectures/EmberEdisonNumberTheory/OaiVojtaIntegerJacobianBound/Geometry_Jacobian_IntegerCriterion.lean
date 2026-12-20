import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaJacobianDetDegree.Geometry_Jacobian_IntegerCriterion
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

open OAI.NumberTheory.Transcendence.Arith
open Gauge

def IntegerJacobianBound : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype A] [DecidableEq A] [Nontrivial A]
      (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
      Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, clearedJacobian Z (N a) ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (P : MvPolynomial I ℤ) (H₀ : ℝ), P ≠ 0 ∧
      ∀ (x : I → ℤ) (y : A → I → ℤ), MvPolynomial.eval x P ≠ 0 →
        (∀ i, x i ≠ 0) → (∀ a i, y a i ≠ 0) → MvPolynomial.eval x Z ≠ 0 →
        (∀ a, MvPolynomial.eval x (clearedJacobian Z (N a)) ≠ 0) →
        (∀ a i, MvPolynomial.eval x (N a i) = MvPolynomial.eval x Z * y a i) →
        ∀ H : ℝ, H₀ ≤ H → (∀ i, |(x i : ℝ)| ≤ Real.exp H) →
        (∀ a i, |(y a i : ℝ)| ≤ Real.exp H) → ∀ c : Place ℚ → A,
        mean (fun v : Place ℚ =>
          Real.log (v.abv (MvPolynomial.eval x (clearedJacobian Z (N (c v))))) -
          arch v (Finset.univ.sum (fun i => Real.log |(y (c v) i : ℝ)|))) ≤ ε * H

end OAI.NumberTheory.Vojta.Geometry.Jacobian

end
