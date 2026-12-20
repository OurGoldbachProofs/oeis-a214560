import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_Basic
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Defs
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Arith_AlgHeight_Operations

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Ultrafield

open Filter OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, CharZero (F i)]

private def cheap (H : ι → ℝ) (x : Ultrafield u F) : Prop :=
  ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i

variable {H : ι → ℝ}

private lemma cheap_mk (a : ∀ i, F i) :
    cheap H (mk (u := u) a) ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  exists_congr fun _ => eventually_congr ((eventually_rep_mk u a).mono fun _ h => by rw [h])

variable [∀ i, Algebra.IsAlgebraic ℚ (F i)]

section
def bddHeight (h : Tendsto H u atTop) : Subfield (Ultrafield u F) := by
  refine
    { carrier := {x | cheap H x}
      zero_mem' := ?zeroClosed
      one_mem' := ?oneClosed
      neg_mem' := ?negClosed
      inv_mem' := ?invClosed
      mul_mem' := ?mulClosed, add_mem' := ?addClosed }
  case zeroClosed =>
    rw [← map_zero mk]
    exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
  case oneClosed =>
    rw [← map_one mk]
    exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
  case negClosed =>
    rintro a ⟨C, ha⟩
    rw [← mk_rep a, ← map_neg]
    exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.neg_apply, height_neg]⟩
  case invClosed =>
    rintro a ⟨C, ha⟩
    rw [← mk_rep a, ← mk_inv]
    exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.inv_apply, height_inv]⟩
  case mulClosed =>
    rintro a b ⟨C, ha⟩ ⟨D, hb⟩
    rw [← mk_rep a, ← mk_rep b, ← map_mul]
    refine (cheap_mk _).mpr ⟨C + D, ?_⟩
    filter_upwards [ha, hb] with i hai hbi
    rw [add_mul]
    exact (height_mul_le ..).trans (add_le_add hai hbi)
  case addClosed =>
    rintro a b ⟨C, ha⟩ ⟨D, hb⟩
    rw [← mk_rep a, ← mk_rep b, ← map_add]
    refine (cheap_mk _).mpr ⟨1 + (C + D), ?_⟩
    filter_upwards [ha, hb, h.eventually (eventually_ge_atTop (Real.log 2))] with i hai hbi hi
    rw [add_mul, one_mul, add_mul]
    exact (height_add_le ..).trans (add_le_add hi (add_le_add hai hbi))

lemma mem_bddHeight {h : Tendsto H u atTop} {x : Ultrafield u F} :
    x ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i :=
  Iff.rfl

lemma mk_mem_bddHeight {h : Tendsto H u atTop} {a : ∀ i, F i} :
    mk a ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  cheap_mk _

end

end OAI.NumberTheory.Vojta.Geometry.Ultrafield
