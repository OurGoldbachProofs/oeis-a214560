import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticLimit_Basic
import Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian.Vojta_Geometry_ArithmeticLimit_Jacobian
import Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian.Vojta_Geometry_Boundary_TruncatedCosts
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound.Geometry_Jacobian_IntegerBound

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Jacobian.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian : (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimitTheorem) := by
  exact OAI.NumberTheory.Vojta.Geometry.arithLimitTheorem
    (OAI.NumberTheory.Vojta.Geometry.Boundary.rational
      OAI.NumberTheory.Vojta.Geometry.Jacobian.integerJacobianBound)
