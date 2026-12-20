import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaClearedJacobianDegree.Jacobian_ClearedDegree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
open scoped BigOperators
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)


lemma totalDegree_clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) :
    (clearedJacobian Z N).totalDegree ≤
      ∑ i, (Z.totalDegree + (N i).totalDegree) := by
  classical
  unfold clearedJacobian
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i, (Z.totalDegree + (N (σ i)).totalDegree) := by
      apply Finset.sum_le_sum
      intro i _
      exact OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.degree_clearedEntry Z (N (σ i)) i
    _ = ∑ i, (Z.totalDegree + (N i).totalDegree) :=
      Equiv.sum_comp σ (fun i => Z.totalDegree + (N i).totalDegree)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
