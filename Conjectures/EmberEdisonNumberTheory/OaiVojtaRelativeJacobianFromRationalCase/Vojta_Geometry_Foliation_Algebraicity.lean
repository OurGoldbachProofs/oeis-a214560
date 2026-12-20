import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_AdelicMetric
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Derivation.Lie

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]

 

def UltrametricSeminorm.Strict {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
    (p : UltrametricSeminorm v E) : Prop :=
  ∀ x, x ≠ 0 → ∀ c : ℝ, 1 < c → ∃ a : K, p x ≤ v a ∧ v a < c * p x

 



def Foliation.Transfer : Prop :=
  ∀ (k K V : Type) [Field k] [Field K] [Algebra k K] [CharZero K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (m : AdelicMetric G (Derivation k K K)),
    m.Good →
    (∀ᵐ v ∂G.μ, (m v).Strict ∧
      (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
      (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1)) →

    (∀ (I : Type) [Fintype I] (x : I → K), AlgebraicIndependent k x →
      ∀ S : Submodule K (Derivation k K K),
        (∀ D : Derivation k K K, D ∈ S ↔ ∀ i, D (x i) = 0) →
        (m.sub S).deg ≤ m.deg) →
    m.MinGE 0

end OAI.NumberTheory.Vojta.Geometry
