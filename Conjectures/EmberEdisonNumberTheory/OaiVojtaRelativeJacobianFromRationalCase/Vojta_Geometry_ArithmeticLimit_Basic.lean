import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_JacobianControl
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι F K : Type} [Field F] [Field K]

namespace ArithmeticLimit

 
def Controlled (u : Ultrafilter ι) {α : ι → Type} (ρ c : (Σ i, α i) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in u, ∀ x, |c ⟨i, x⟩| ≤ C * ρ ⟨i, x⟩

 
def step {L : Type} [Field L] [NumberField L] (w : Place L) : ℝ :=
  w.base.elim 0 fun p ↦ Real.log p.val

 
def restrict {V : Type} [MeasurableSpace V] (G : GloballyValuedField F V) (σ : K →+* F) :
    GloballyValuedField K V where
  μ := G.μ
  abs v := (G.abs v).comp σ.injective
  nonarch v x y := by
    change G.abs v (σ (x + y)) ≤ _
    rw [map_add]
    exact G.nonarch v _ _
  integrable x := G.integrable (σ x)
  prod_eq x := G.prod_eq (σ x)
  small := G.small.imp (fun (_hc : Countable F) ↦ σ.injective.countable) id

def RationalImage (u : Ultrafilter ι) {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) (σ : K →+* F) : Prop :=
  ∀ x, ∃ y : ι → ℚ, Ultrafield.mk (fun i ↦ (y i : N i)) = φ (σ x)

end ArithmeticLimit

open ArithmeticLimit

 




structure ArithmeticLimit (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) where
  V : Type
  [meas : MeasurableSpace V]
  G : GloballyValuedField F V
  spot : V → Ultrafilter (Σ i, Place (N i))
  proj (v) : Tendsto (fun z : Σ i, Place (N i) ↦ z.1) (spot v) u
  scl : (Σ i, Place (N i)) → ℝ
  scl_pos (z) : 0 < scl z
  τ : V → ℝ
  τ_nonneg (v) : 0 ≤ τ v
  τ_meas : Measurable τ
  τ_lim (v) :
    Tendsto (fun z ↦ step z.2 / scl z) (spot v) (𝓝 (τ v)) ∨
    τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / scl z) (spot v) atTop
  ρ : (Σ i, Place (N i)) → ℝ
  ρ_nonneg (z) : 0 ≤ ρ z
  ctrl {x X} (hX : Ultrafield.mk X = φ x) :
    Controlled u ρ (fun z ↦ Real.log (z.2.abv (X z.1)))
  val_lim (v) {x X} (hX : Ultrafield.mk X = φ x) :
    Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / scl z) (spot v) (𝓝 (Real.log (G.abs v x)))
  trivial_nat (v) (n : ℕ) (hn : n ≠ 0) : G.abs v (n : F) = 1
  integral {c} (hc : Controlled u ρ c) :
    ∃ g, Integrable g G.μ ∧ (∀ v, Tendsto (fun z ↦ c z / scl z) (spot v) (𝓝 (g v))) ∧
      Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
        (𝓝 (∫ v, g v ∂G.μ))


instance arithmeticLimitMeasurableSpace {u : Ultrafilter ι} {h : ι → ℝ}
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    {φ : F →+* Ultrafield u N} (ℓ : ArithmeticLimit u h N φ) : MeasurableSpace ℓ.V := ℓ.meas

def ArithmeticLimit.Jacobian {u : Ultrafilter ι} {h : ι → ℝ} {N : ι → Type} [∀ i, Field (N i)]
    [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N} (L : ArithmeticLimit u h N φ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : K →+* F), RationalImage u φ σ →
    (restrict L.G σ).Steps L.τ ∧ (restrict L.G σ).LogJac ℚ L.τ

 
def ArithmeticLimitTheorem : Prop :=
  ∀ {ι F : Type} [Field F] [Countable F] (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N),
    Tendsto h u atTop →
    (∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) →
    ∃ L : ArithmeticLimit u h N φ, L.Jacobian

end OAI.NumberTheory.Vojta.Geometry
end
end
