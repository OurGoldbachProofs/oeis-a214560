import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_AdelicMetric
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws.Geometry_LogDifferential_Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {K V : Type} [Field K] [MeasurableSpace V]

 
structure Steps (G : GloballyValuedField K V) (τ : V → ℝ) : Prop where
  meas : AEMeasurable τ G.μ
  nonneg : ∀ᵐ v ∂G.μ, 0 ≤ τ v
  discrete : ∀ᵐ v ∂G.μ, ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x)

def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v

 
def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
