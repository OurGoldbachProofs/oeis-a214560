import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound.Geometry_Jacobian_ObstructionCriterion
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

 

structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a

namespace Plan
variable {σ α : Type} (g : Plan σ α)

 
def price (z : σ → ℤ) (r : ℝ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval z (g.q a) : ℚ)) + Gauge.arch v (r * g.K a)

 

structure Point (u k h : ℝ) (z : σ → ℤ) (r : ℝ) : Prop where
  floor : 1 ≤ u * h
  small : ∀ i, |(z i : ℝ)| ≤ exp (2 * h / k)
  nn : 0 ≤ r
  width : r ≤ h
  bound : ∀ i, |(z i : ℝ)| + 1 ≤ exp r
  width_deg : ∀ a, r * (g.q a).totalDegree ≤ h
  width_budget : ∀ a, r * g.K a ≤ h
  q_ne : ∀ a, eval z (g.q a) ≠ 0
  q_bound : ∀ a, ‖translate z (g.q a)‖ ≤ exp h
  saved : ∃ a : Place ℚ → α,
    (Gauge.mean fun v => g.price z r (a v) v) ≤ -(50 * u) * h

 




def Covered (s : ℕ) [NeZero s] (E u : ℝ) (pts : Set (σ → ℤ)) : Prop :=
  ∀ sel : Finset (σ → ℤ), (sel : Set (σ → ℤ)) ⊆ pts →
    ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ (s - 1)
      let zw (z : σ → ℤ) (i : σ) : W p s (ZMod p) := z i
      ∃ Ψ : WP σ s (ZMod p),
        (∀ z ∈ sel, ¬ Low (wt p) (u * D) (shift (zw z) Ψ)) ∧
        ∀ a, ∃ R : WP σ s (ZMod p),
          Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
          ∀ z ∈ sel, Jet (zw z) (2 * u * D)
            (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ

end Plan

 
def Obstruction : Prop :=
  ∀ {α : Type} [Fintype α] [Nontrivial α]
    (s : ℕ) [NeZero s] (E u : ℝ), 10^6 ≤ s → 0 ≤ E → 0 < u → u ≤ 1/100 →
    ∀ᶠ k : ℝ in atTop,
      ∀ {σ : Type} [Fintype σ] [Nonempty σ] (g : Plan σ α) (pts : Set (σ → ℤ)),
        g.Covered s E u pts → ∀ᶠ h : ℝ in atTop, ∀ z ∈ pts, ∀ r, ¬ g.Point u k h z r

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
