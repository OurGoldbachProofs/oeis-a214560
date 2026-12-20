import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators.Vojta_Geometry_JetCounting_TypicalMonomials
import Mathlib.Analysis.SpecialFunctions.Exp

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {I : Type} [Fintype I] {m : ℕ}

 
def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)

def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D

 

def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card

 
def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
