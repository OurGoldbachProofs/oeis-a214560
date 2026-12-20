import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part003Factor
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part031Geometry
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part065Convex
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part087Descent
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Cost.UpperCold
section

/-! # Cold prices as upper prices -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {F : Type} [Field F]

/-- Cost of a wire at any price equals distance times log size. -/
theorem price_val_wire {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X F) =
      ↑(dist a b * Real.log (Nat.card X)) := by
  classical
  rw [P.val_wire, Flat.Cap.width_pair]

theorem price_val_wire_le {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] :
    P.val (Layout.wire a b X) (wire X F) ≤
      ↑(dist a b * Real.log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [show wire X F = 0 from Subsingleton.elim .., P.val_zero]
    exact bot_le
  · exact (price_val_wire ..).le

def UpperPrice.ofCold (H : ColdPrice F) : UpperPrice F where
  Cheap L T b := H.val L T ≤ ↑b
  mono' h hb := h.trans (WithBot.coe_le_coe.mpr hb)
  zero L b := by rw [H.val_zero]; exact bot_le
  tmul' h h' := by
    rw [H.val_tmul, WithBot.coe_add]
    exact add_le_add h h'
  res' h hr := (H.val_le_of_res hr).trans h
  sum hs hL _ h := by
    rw [WithBot.coe_add]
    exact H.val_sum_le hs hL h
  tpi h := by
    rw [H.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum fun i _ => h i
  wire := price_val_wire_le H.toPrice

theorem UpperPrice.ofCold_cheap (H : ColdPrice F)
    {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b : ℝ} :
    (UpperPrice.ofCold H).Cheap L T b ↔ H.val L T ≤ ↑b := Iff.rfl

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.UpperLift
section

/-!
# The one-sided residue upper price

We construct a residue upper price from a sufficiently hot sample. Compare
`prices:residue` in §9 of ABC. Here we work before completion,
use globally integral lifts, and replace the o(1) comparison error by
width times log 2. For upper bounds we don't choose canonical lifts:
an upper price certifies that *some* cheap lift exists, and all operations
are done on the lifts, avoiding any comparison cost!

In two places we need to compare lifts of a nonzero tensor. Under width
and format bounds, all these costs are nonnegative (the lifts have a unit
entry), and the difference tensor of any two lifts costs ≤ 0 (we take
the temperature high enough to offset width times log of total size).
Thus they agree up to width times log 2 by pricing one lift as the other
plus the difference tensor.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Lift

open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ### Lifting through a surjective coefficient map -/

variable {X Y : Type}

section

variable {R F : Type} [CommRing R] [CommRing F] (f : R →+* F)

lemma comp_tmul (T : X → R) (U : Y → R) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext fun _ => map_mul ..

lemma comp_tpi {I : Type} [Fintype I] {X : I → Type} (T : ∀ i, X i → R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext fun _ => map_prod ..

lemma comp_wire :
    f ∘ wire X R = wire X F := by
  funext x
  simp [wire]

lemma comp_sum {I : Type} [Fintype I] (T : I → X → R) :
    f ∘ (∑ i, T i) = ∑ i, f ∘ T i := by
  funext x
  simp

variable {f}

lemma lift_pure (surj : Function.Surjective f)
    {S : Type} {L : Layout S X} {T : X → F} (h : L.Pure T) :
    ∃ U : X → R, L.Pure U ∧ f ∘ U = T := by
  choose g hg using surj
  obtain ⟨s, c, a, ha, e⟩ := h
  refine ⟨fun x => g c * ∏ i ∈ s, g (a i x),
    ⟨s, g c, fun i => g ∘ a i, fun i => (ha i).then_apply g, fun _ => rfl⟩, ?_⟩
  ext
  simp [e, hg]

end

/-! ### The one-sided upper price -/

variable {K F : Type} [Field K] [NumberField K] [Field F]
variable {H : ColdPrice K} {t : ℝ} {v : FinPlace K} {red : 𝓞 K →+* F}
variable (P : H.Sample (RingHom.id K) t v) (surj : Function.Surjective red)

lemma av_le_one (x : 𝓞 K) : P.av ((algebraMap (𝓞 K) K) x) ≤ 1 :=
  abv_le_one_of_isIntegral P.price.ultra x.property

include surj in
def upperPrice : UpperPrice F where
  Cheap {X} _ L T c := ∃ U, red ∘ U = T ∧ P.price.val L ((algebraMap (𝓞 K) K) ∘ U) ≤ ↑c
  mono' h hb := by
    obtain ⟨T, rfl, hT⟩ := h
    exact ⟨T, rfl, hT.trans (WithBot.coe_le_coe.mpr hb)⟩
  zero L b := ⟨0, by simp, by simp⟩
  tmul' h h' := by
    obtain ⟨T, rfl, hT⟩ := h
    obtain ⟨U, rfl, hU⟩ := h'
    refine ⟨tmul T U, comp_tmul .., ?_⟩
    rw [comp_tmul, P.price.val_tmul, WithBot.coe_add]
    exact add_le_add hT hU
  tpi h := by
    choose T he hT using h
    cases funext he
    refine ⟨tpi T, comp_tpi .., ?_⟩
    rw [comp_tpi, P.price.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum (fun i _ => hT i)
  sum hs hL _ h := by
    choose T he hT using h
    cases funext he
    refine ⟨_, comp_sum red T, ?_⟩
    rw [comp_sum, WithBot.coe_add]
    exact P.price.val_sum_le hs hL hT
  wire a b X := by
    refine ⟨wire _ _, comp_wire .., ?_⟩
    rw [comp_wire]
    exact price_val_wire_le ..
  res' := by
    intro X Y _ _ L M _ _ _ h hr
    obtain ⟨T, rfl, hT⟩ := h
    let := Fintype.ofFinite X
    obtain ⟨_, hp, e⟩ := (Layout.res_iff ..).mp hr
    obtain ⟨g, hg, rfl⟩ := lift_pure surj hp
    refine ⟨fun y => ∑ x, T x * g (x, y), ?_, le_trans ?_ hT⟩
    · ext; simp [e]
    · exact P.price.mono_kernel (hg.hom ((algebraMap (𝓞 K) K))) (fun _ => av_le_one P _) (by simp)

/-! ### Comparing lifts -/

variable {w : ℝ} {n : ℕ}
variable (unit : ∀ x, red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1)
variable (small : ∀ x, red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w * Real.log n)))

section Comparison

variable [Finite X] {L : Layout Plane X} {s : Finset Plane}

include unit in
lemma val_nonneg (L : Layout Plane X) {T : X → 𝓞 K} (h : red ∘ T ≠ 0) :
    0 ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (P.price.entry_le_val L ((algebraMap (𝓞 K) K) ∘ T) x)
  rw [Function.comp_apply, unit _ hx, logBot_one]

include small in
lemma val_sub_nonpos (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n)
    {T U : X → 𝓞 K} (he : red ∘ T = red ∘ U) :
    P.price.val L (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ≤ 0 := by
  have logle : Real.log (Nat.card X) ≤ Real.log n := by
    by_cases hz : Nat.card X = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
  refine le_trans (P.price.val_le_of_entry_le (b := ↑(-(w * Real.log n))) hs hL ?_) ?_
  · intro x
    rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub]
    exact small _ (by rw [map_sub, sub_eq_zero]; exact congrFun he x)
  rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe, add_comm,
    ← sub_eq_add_neg, sub_nonpos]
  exact mul_le_mul hw logle (Real.log_natCast_nonneg _) ((P.price.width_nonneg _ hs).trans hw)

include unit small in
/-- If a nonzero residue tensor is Cheap, *any* lift has cost at most
that plus width times log 2. -/
lemma val_lift_le {c : ℝ} {T : X → 𝓞 K} (h : red ∘ T ≠ 0)
    (hc : (upperPrice P surj).Cheap L (red ∘ T) c)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n) :
    P.price.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ ↑(c + Flat.width s * Real.log 2) := by
  obtain ⟨U, he, hU⟩ := hc
  have hu := val_nonneg P unit L (he.symm ▸ h : red ∘ U ≠ 0)
  have herr := (val_sub_nonpos P small hs hL hw hn he.symm).trans hu
  have hadd := P.price.val_add_le hs hL (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ((algebraMap (𝓞 K) K) ∘ U)
  rw [sub_add_cancel, max_eq_right herr] at hadd
  rw [WithBot.coe_add]
  exact hadd.trans (add_le_add hU le_rfl)

end Comparison

/-! ### The two comparisons -/

include unit small

/-- Use the lift from the first endpoint, compare at the second. -/
lemma hasMid : (upperPrice P surj).HasMid w n := by
  intro X I _ L a b U u v ha hb s hs hL hw hn
  rcases eq_or_ne U 0 with rfl | h
  · exact (upperPrice P surj).zero ..
  obtain ⟨T, rfl, ha⟩ := ha
  have hb' := val_lift_le P surj unit small h hb hs hL hw hn
  refine ⟨T, rfl, ?_⟩
  by_cases hz : (algebraMap (𝓞 K) K) ∘ T = 0
  · simp [hz]
  rw [P.price.val_eq_real _ hz, WithBot.coe_le_coe] at ha hb' ⊢
  have h2 : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  refine le_trans ((P.price.convexOn_real L ((algebraMap (𝓞 K) K) ∘ T)).2
    (Set.mem_univ a) (Set.mem_univ b) h2 h2 (by norm_num)) ?_
  dsimp only [smul_eq_mul]
  linarith only [ha, hb']

include surj in
/-- A hot sample yields an upper price recovering on a chosen integral
tensor. Here:
* `P` is a sample of cold price `H`;
* `surj` says reduction is onto;
* `unit` handles elements with nonzero residue;
* `small` expresses that the temperature is high enough to make
  elements with zero residue cheap enough (-width bound times log of
  format size bound);
* `hnz` means `T`, if nonzero upstairs, remains nonzero on reduction;
* `close` bounds the price gap of `T` by 1.
-/
theorem exists_recovers [Finite X] {L : Layout Plane X} {T : X → 𝓞 K}
    (hnz : (algebraMap (𝓞 K) K) ∘ T ≠ 0 → red ∘ T ≠ 0)
    (close : H.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T) + 1) :
    ∃ R : UpperPrice F, R.Recovers w n H red L T := by
  refine ⟨upperPrice P surj, hasMid P surj unit small, ?_, ?_⟩
  · intro Y _ M U _ h
    exact ⟨U, rfl, (P.upper M (fun _ => av_le_one P _)).trans h⟩
  intro Y _ _ a b c hc s hs hL ha hb hw hn
  by_cases hz : (algebraMap (𝓞 K) K) ∘ T = 0
  · simp [hz]
  -- Compare the canonical lift T ⊗ wire with the cheap lift.
  have hnzw : tmul (red ∘ T) (wire Y F) ≠ 0 := by
    refine tmul_ne_zero (hnz hz) ?_
    exact Function.ne_iff.mpr ⟨(Classical.ofNonempty, Classical.ofNonempty), by simp [wire]⟩
  have hsupp : (L.prod (Layout.wire a b Y)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hL <|
      (Layout.supp_prod ..).trans <| Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))
  rw [← comp_wire red, ← comp_tmul] at hc hnzw
  have h := val_lift_le P surj unit small hnzw hc hs hsupp hw
    (by simpa [Nat.card_prod, sq] using hn)
  rw [comp_tmul, comp_wire, P.price.val_tmul, price_val_wire] at h
  refine le_trans (add_le_add close le_rfl) ?_
  rw [add_right_comm, WithBot.coe_add, WithBot.coe_one]
  exact add_le_add h le_rfl

end OAI.NumberTheory.ABC.Cost.Lift

end
end

-- OAI.NumberTheory.ABC.Cost.UpperRecovery
section

/-!
# Recovery from finite price comparison

Provides the residue comparison of §9 (`prices:residue`) in the form
of Recovery, suited to a one-sided proof. For the comparison we only
require recovery of the cold price on just one fixed integral tensor T,
augmented with a wire whose size can vary with residue characteristic p.
All other transfers needed in the application are *upper bounds* in
the residue field.

At our fixed (high) thermal parameter, the finite price comparison ProductFormulaAt
lets us select, at all but finitely many places, a sample
whose evaluation of T approximates the cold price to within 1. Moreover,
each sample is dominated by cold price on *all* integral tensors. From
these samples we get residue upper prices as in Lift. We take the thermal
parameter
  t := max (w * D) 1 * degree,
for width bound w and format size bound p^D. This way any lift of residue
zero has log cost per entry at most -(t/e) log p (ramification index e),
as negative as required to control the whole tensor. Our conclusion has no
unramified hypothesis and even works for arbitrary residue fields; for
the statement in terms of rational primes see `recovery_of_productFormulaAt`.

Notice t depends on the field degree, so no uniform threshold for
all sufficiently large primes as the field varies is asserted (nor
needed). There is no dependence-on-degree in the actual error bounds.
-/

namespace OAI.NumberTheory.ABC.Cost

open NumberField Filter OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K X : Type} [Field K] [NumberField K]
variable (H : ColdPrice K) (h : H.ProductFormulaAt (RingHom.id K))

include h in
/-- Cofinitely often, a sample approximates one chosen cold price. -/
lemma eventually_close [Finite X] (L : Layout Plane X) {T : X → K}
    (hi : ∀ x, IsIntegral ℤ (T x)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.val L T ≤ P.price.val L T + 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact .of_forall fun v => ⟨(h.sample_nonempty ht v).some, by simp⟩
  -- If there were infinitely many bad places, query ProductFormulaAt at
  -- sufficiently many of them. Each negative contribution is
  -- bounded away from zero; their sum eventually beats t * arch.
  rw [eventually_cofinite]
  by_contra bad
  let δ : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (t * Price.arch T / δ)
  obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq bad m
  obtain ⟨P, hP⟩ := h L hT hi s ht
  refine hP.not_gt (lt_of_le_of_lt
    (add_le_add (Finset.sum_le_sum (g := fun _ => -δ) ?_) le_rfl) ?_)
  · intro v _
    have gap : (P v).price.real L T - H.real L T ≤ -1 := by
      by_contra! hg
      refine hs v.property ⟨P v, ?_⟩
      rw [H.val_eq_real _ hT, (P v).price.val_eq_real _ hT,
        ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith only [hg]
    refine le_trans (mul_le_mul_of_nonneg_left gap v.val.place.weight_pos.le) ?_
    simpa using neg_le_neg v.val.place.inv_finrank_le_weight
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, e, nsmul_eq_mul]
  linarith only [(div_lt_iff₀ hδ).mp hm]

/-- Cost of an entry reducing to zero. -/
lemma log_av_le {v : FinPlace K} {t w : ℝ} {D : ℕ}
    (P : H.Sample (RingHom.id K) t v)
    (ht : 0 < t) (hbig : w * D * v.e ≤ t)
    (x : 𝓞 K) (hx : x ∈ v.asIdeal) :
    logBot (P.av (algebraMap _ K x)) ≤ ↑(-(w * Real.log ((v.resPrime.val ^ D : ℕ) : ℝ))) := by
  have bound : v.abv (x : K) ≤ v.step⁻¹ := by
    simpa using (v.mem_pow_iff x 1).mp (by rwa [pow_one])
  change logBot (P.av ((RingHom.id K) (x : K))) ≤ _
  rw [P.av_map]
  refine le_trans (logBot_mono (Real.rpow_nonneg (v.abv.nonneg _) _)
    (Real.rpow_le_rpow (v.abv.nonneg _) bound ht.le)) ?_
  have pos := inv_pos.mpr v.step_pos
  rw [logBot_of_ne_zero (Real.rpow_pos_of_pos pos _).ne', WithBot.coe_le_coe,
    Real.log_rpow pos, Real.log_inv, mul_neg, neg_le_neg_iff, Nat.cast_pow, Real.log_pow,
    ← v.step_pow_e, Real.log_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbig (Real.log_nonneg v.one_lt_step.le)

lemma eventually_unit_entry (T : X → 𝓞 K) :
    ∀ᶠ v : FinPlace K in cofinite,
      algebraMap _ K ∘ T ≠ 0 → ∃ x, T x ∉ v.asIdeal := by
  rcases eq_or_ne (algebraMap _ K ∘ T) 0 with hz | hn
  · simp [hz]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hx)] with v hv _
  exact ⟨x, (v.abv_eq_one_iff _).mp hv⟩

include h in
/-- Upper price recovery for cofinitely many finite places v,
size bound p^D where p is the residue characteristic of v. -/
theorem eventually_recovers [Finite X]
    (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ {F : Type} [Field F] (red : 𝓞 K →+* F),
      RingHom.ker red = v.asIdeal → Function.Surjective red →
      ∃ R : UpperPrice F, R.Recovers w (v.resPrime.val ^ D) H red L T := by
  let t : ℝ := max (w * D) 1 * Module.finrank ℚ K
  have hmax := zero_lt_one.trans_le (le_max_right (w * D) 1)
  have ht : 0 < t := mul_pos hmax (by exact_mod_cast Module.finrank_pos)
  have hi : ∀ x, IsIntegral ℤ ((algebraMap _ K ∘ T) x) := fun x => (T x).property
  filter_upwards [eventually_close H h L hi ht, eventually_unit_entry T]
    with v hP hnz F _ red ker surj
  obtain ⟨P, hP⟩ := hP
  have kernel (x) : red x = 0 ↔ x ∈ v.asIdeal := by rw [← ker]; rfl
  refine Lift.exists_recovers P surj ?_ ?_ ?_ hP
  · intro x hx
    have hv := (v.abv_eq_one_iff x).mpr ((kernel x).not.mp hx)
    change P.av ((RingHom.id K) (x : K)) = 1
    rw [P.av_map, hv, Real.one_rpow]
  · intro x hx
    refine log_av_le H P ht ?_ x ((kernel x).mp hx)
    have he : v.e ≤ Module.finrank ℚ K :=
      (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
    exact mul_le_mul (le_max_left ..) (by exact_mod_cast he) (by positivity) hmax.le
  · intro hz
    obtain ⟨x, hx⟩ := hnz hz
    exact Function.ne_iff.mpr ⟨x, (kernel _).not.mpr hx⟩

include h in
/-- Residue upper price recovery follows from finite price comparison
at the identity on K. -/
theorem recovery_of_productFormulaAt : Recovery H := by
  intro X _ L T w D
  have hcoe := (eventually_recovers H h L T w D).filter_mono
    (comap_cofinite_le fun v => v.resPrime.val)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [eventually_comap.mp hcoe] with p hp _ red
  have prime : p.Prime := Fact.out
  have pmem : (p : 𝓞 K) ∈ RingHom.ker red := by simp
  have nb : RingHom.ker red ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at pmem
    exact prime.ne_zero (by exact_mod_cast pmem)
  let v : FinPlace K := ⟨_, RingHom.ker_isPrime red, nb⟩
  have res := (v.prime_mem_iff _ prime).mp pmem
  simpa only [res] using hp v res red rfl (ZMod.ringHom_surjective red)

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.TailCuts
section

/-!
# Two matrix ranks of the same tail tensor

Section 12.1, Horizontal rank and Vertical rank.

Rather than a spanning set for the vertical flattening, we use the explicit
factorization of each slice as a transport coefficient times a slice depending
only on label and masks; thus the vertical rank is bounded by
`N * (mMinus * mPlus)^n`. This potentially weaker bound suffices.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

/-! ## Rectangle flattenings -/

section
variable {A L M T F : Type}

/-- Horizontal transmission: left column to right column. -/
def hcut (Z : A × L × M × T → F) : Matrix (M × T) (A × L) F :=
  Matrix.of fun mt al => Z (al.1, al.2, mt.1, mt.2)

/-- Vertical transmission: bottom row to top row. -/
def vcut (Z : A × L × M × T → F) : Matrix (L × M) (A × T) F :=
  Matrix.of fun lm at' => Z (at'.1, lm.1, lm.2, at'.2)

end

open OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open Real (exp)

variable {I D b V A C F : Type} [Field F] {n : ℕ}

variable (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    [Fintype I] [Fintype D] [Fintype b] [Fintype V]

/-- Horizontal rank bound from the common-kernel splitting.
To use the stack rank lemma we re-attach each transport-axis pair to its packet data:
now we have local matrices of input width Db, and the difference of these local
matrices is exactly the discrepancy of the transport data. -/
theorem rank_hcut_tail {lam κ B r : ℝ}
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B)))
    (hsplit : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (card (D × b) : ℝ) ^ n)
      (hcut (tailTensor β m l R f g)) := by
  let P (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * f (m x) v a
  let Q (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * g i j (l y) v a
  have hpq (i : I) (j : Fin n) :
      Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j := by
    ext
    exact mul_sub ..
  simp only [hpq] at hsplit
  have stack := hsplit.rank_stack_tail P Q hd hd' hr hcost
  have eqn : hcut (tailTensor β m l R f g) =
      (vcat (fun i => tail β (P i) (Q i))).submatrix
        (fun ((i, y), v) => (i, fun j => (y j, v j)))
        (fun (a, x) j => (x j, a j)) := by
    ext ⟨⟨i, y⟩, v⟩ ⟨a, x⟩
    simp only [hcut, tailTensor, Matrix.of_apply, Matrix.submatrix_apply, vcat, tail,
      Matrix.sum_apply, Finset.mul_sum, piKronecker_apply, ← Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl (fun J _ => Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ J <;> simp [hj, P, Q, mul_sub]
  rw [eqn]
  exact stack.submatrix _ _

private theorem rank_of_rows {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    {Z : Matrix S T F} (r : S → F) (s : S → U) (Y : Matrix U T F)
    (h : ∀ x y, Z x y = r x * Y (s x) y) : LowRank (card U) Z := by
  classical
  have : Z = Matrix.diagonal r * Y.submatrix s id := by
    ext x y
    simpa using h x y
  rw [this]
  exact ((LowRank.height Y).submatrix s id).mul_left _

/-- Vertical rank bounded independently of D and V. -/
theorem rank_vcut_tail [Fintype A] [Fintype C] :
    LowRank (card (I × (Fin n → A) × (Fin n → C)))
      (vcut (tailTensor β m l R f g)) :=
  rank_of_rows
    (fun (x, i, y) => ∏ j, R i j (y j) (x j))
    (fun (x, i, y) => (i, m ∘ x, l ∘ y))
    (.of fun (i, α, δ) (a, v) => tail β (f ∘ α) (fun j => g i j (δ j)) v a)
    (fun _ _ => rfl)

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.UpperMatrix
section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence Tensor

variable {F X Y X' Y' : Type} [Field F] [Fintype X] [Fintype Y]

/-- Left and right multiplication give layout restriction. -/
theorem res_matrix {S : Type} (a b : S)
    (A : Matrix X Y F) (B : Matrix X' Y' F)
    (L : Matrix X' X F) (M : Matrix Y Y' F) (h : L * A * M = B) :
    ((Layout.atom a X).prod (Layout.atom b Y)).Res (fun p => A p.1 p.2)
      ((Layout.atom a X').prod (Layout.atom b Y')) (fun p => B p.1 p.2) := by
  subst B
  rw [Layout.res_iff]
  refine ⟨fun p => L p.2.1 p.1.1 * M p.1.2 p.2.2, Layout.Pure.mul ?_ ?_, ?_⟩
  · refine Layout.At.pure (s := a) ?_
    intro p q h
    dsimp only
    rw [h.1.1 rfl, h.2.1 rfl]
  · refine Layout.At.pure (s := b) ?_
    intro p q h
    dsimp only
    rw [h.1.2 rfl, h.2.2 rfl]
  · intro p
    rw [Matrix.mul_assoc, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))

private theorem one_wire (n : ℕ) :
    (fun p : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) F) p.1 p.2)
      = wire _ F := by
  ext p
  rw [Matrix.one_apply, wire]
  split_ifs <;> rfl

theorem UpperPrice.matrix (R : UpperPrice F) (a b : Plane) (T : Matrix X Y F) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * Real.log T.rank) := by
  obtain ⟨L,M,he⟩ := MatrixApprox.factor_rank T
  have h := R.wire a b (Fin T.rank)
  rw [← one_wire, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h.res (res_matrix a b 1 T L M (by rw [Matrix.mul_one, he]))

omit [Fintype X] in
theorem eq_zero_of_rank_eq_zero {T : Matrix X Y F} (h : T.rank = 0) : T = 0 := by
  exact MatrixApprox.LowRank.eq_zero (by simp [MatrixApprox.LowRank, h])

theorem UpperPrice.matrix_of_rank_le (R : UpperPrice F) (a b : Plane)
    {T : Matrix X Y F} {r : ℝ} (h : T.rank ≤ Real.exp r) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * r) := by
  by_cases hz : T.rank = 0
  · rw [eq_zero_of_rank_eq_zero hz]
    exact R.zero ..
  refine (R.matrix a b T).mono (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h

theorem cold_val_matrix (H : ColdPrice F) (a b : Plane)
    (T : Matrix X Y F) (h : T.rank ≠ 0) :
    H.val ((Layout.atom a X).prod (Layout.atom b Y)) (fun p => T p.1 p.2)
      = ↑(dist a b * Real.log T.rank) := by
  apply le_antisymm ((UpperPrice.ofCold_cheap H).mp ((UpperPrice.ofCold H).matrix a b T))
  obtain ⟨L,M,he⟩ := MatrixApprox.op_to_rank T
  have : NeZero T.rank := ⟨h⟩
  have hle := H.val_le_of_res (res_matrix a b T 1 L M he)
  rw [one_wire] at hle
  have hw := price_val_wire H.toPrice a b (Fin T.rank)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hw
  rw [← hw]
  exact hle

theorem cold_real_matrix (H : ColdPrice F) (a b : Plane) (T : Matrix X Y F) :
    H.real ((Layout.atom a X).prod (Layout.atom b Y)) (fun p => T p.1 p.2)
      = dist a b * Real.log T.rank := by
  by_cases h : T.rank = 0
  · rw [h, Nat.cast_zero, Real.log_zero, mul_zero, eq_zero_of_rank_eq_zero h]
    exact H.real_zero ..
  rw [FlexPrice.real, cold_val_matrix H a b T h]
  rfl

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.TailRectangle
section

/-!
# Rectangle estimate from two ranks

`UpperPrice.cheap_rectangle` is the variant of the rectangle estimate
of Section 10 needed in Section 12.1.

We place packet legs at the bottom corners of the unit-width rectangle
and transport legs at the top corners. This placement is the midpoint of
a horizontal two-point placement and a vertical two-point placement.
Thus we can pay with a combination of two flattening ranks, with only
a constant overhead from the upper price midpoint rule.

We also incorporate the cost to move the packet legs out to A and T
(left and right, respectively).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)

variable {A L M T F : Type}

private abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))

private theorem map_quad {S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t : Layout S (A × L × M × T)).map f =
      quad (f a) (f l) (f m) (f t) := by
  simp only [quad, Layout.map_prod, Layout.map_atom]

variable [Field F] [Fintype A] [Fintype L] [Fintype M] [Fintype T]
variable (R : UpperPrice F)

include R

/-- Horizontal collapse has price bounded by the hcut rank. -/
private theorem cheap_horizontal (x y : Plane) {Z : A × L × M × T → F} {h : ℝ}
    (hh : (hcut Z).rank ≤ exp h) :
    R.Cheap (quad x x y y) Z (dist y x * h) := by
  refine (R.matrix_of_rank_le y x hh).of_pull
    (fun (a, l, m, t) => ((m, t), (a, l))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.2.1 e) (r.2.2.2 e), fun e => Prod.ext (r.1 e) (r.2.1 e)⟩

/-- Vertical collapse has price bounded by the vcut rank. -/
private theorem cheap_vertical (x y : Plane) {Z : A × L × M × T → F} {v : ℝ}
    (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad x y y x) Z (dist y x * v) := by
  refine (R.matrix_of_rank_le y x hv).of_pull
    (fun (a, l, m, t) => ((l, m), (a, t))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.1 e) (r.2.2.1 e), fun e => Prod.ext (r.1 e) (r.2.2.2 e)⟩

/-- Midpoint step on the rectangle itself. We take nonnegative height here. -/
private theorem cheap_mid (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad s.L0 s.L s.M s.M0) Z (h + s.t * v + log 2) := by
  let layout : Layout (ℝ × ℝ) (A × L × M × T) :=
    quad (0, 0) (0, s.t) (1, s.t) (1, 0)
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2 * z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt 0 (2 * z.2)
  have dx : dist (pt 2 0) (pt 0 0) = 2 := by
    rw [dist_comm, Scene.dist_pt]
    simp
  have dy : dist (pt 0 (2 * s.t)) (pt 0 0) = 2 * s.t := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by positivity : 0 ≤ 2 * s.t)
  have horiz_layout : layout.map horizontal =
      quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0) := by
    simp only [layout, map_quad, horizontal, mul_zero, mul_one]
  have horiz : R.Cheap (layout.map horizontal) Z (2 * h) := by
    simpa only [horiz_layout, dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2 * s.t * v) := by
    simpa only [layout, map_quad, vertical, mul_zero, dy] using
      cheap_vertical R (pt 0 0) (pt 0 (2 * s.t)) hv
  let sites : Finset Plane := {pt 2 0, pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites : Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2 := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2 : ℝ)⁻¹ • vertical + (2 : ℝ)⁻¹ • horizontal) (x, y) = pt x y := by
    ext i
    fin_cases i <;> simp [horizontal, vertical, Scene.pt]
  rw [width] at middle
  simp only [layout, map_quad, point] at middle
  exact middle.mono (by linarith only)

private theorem move {a l m t : Plane} (a' t' : Plane) {Z : A × L × M × T → F} {b : ℝ}
    (hc : R.Cheap (quad a l m t) Z b) :
    R.Cheap (quad a' l m t') Z
      (b + (dist a a' * log (Nat.card A) + dist t t' * log (Nat.card T))) := by
  -- Tensor with wires a-a' and t-t'; sum the shared packet indices at
  -- their old positions, exposing them at the outer ends of the wires.
  refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
    ((Layout.atom a A).prod (.atom t T))
    (fun ((i', x, y, j'), (i, j)) => ((i, x, y, j), (i, i'), (j, j'))) (fun _ => 1)
    ?_ (Layout.pure_const ..) ?_
  · intro _ _ _ h
    exact ⟨⟨h.2.1, h.1.2.1, h.1.2.2.1, h.2.2⟩, ⟨h.2.1, h.1.1⟩, h.2.2, h.1.2.2.2⟩
  · rintro ⟨i, x, y, j⟩
    classical
    simp [Fintype.sum_prod_type, OAI.NumberTheory.Transcendence.Tensor.wire]

/-- Rectangle inequality including outward motions along the bottom row. -/
theorem cheap_rectangle (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap
      ((Layout.atom s.A A).prod
        ((Layout.atom s.L L).prod ((Layout.atom s.M M).prod (.atom s.T T))))
      Z (h + s.t * v + log 2 + (log (Fintype.card A) + s.g * log (Fintype.card T))) := by
  have hc := cheap_mid R s ht mid hw hn hh hv
  simpa only [dist_comm s.L0 s.A, s.dist_AL0, s.dist_M0T, one_mul,
    Nat.card_eq_fintype_card] using move R s.A s.T hc

end OAI.NumberTheory.ABC.Cost.UpperPrice

end
end

-- OAI.NumberTheory.ABC.Cost.TailResult
section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open Fintype (card)
open Real (log exp)

variable (σ : Scale)

/-- Threshold between few and many selected channels in StackRank. -/
private def thresh := σ.beta * σ.n / 2

/-- Budget for the log number of labels. -/
private def labelCost := 1001 * σ.n * σ.B

/-- Adjustment to horizontal log rank relative to full input dimension. -/
private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)

/-- Vertical log-rank budget. -/
private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))

private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  rw [Scale.B_eq]; unfold thresh Scale.beta Scale.lam
  field_simp

/-- With many tiny errors the saving is adequate even paying for all labels. -/
private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa; simp only [Scale.B_eq]
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]

/-- Compare terms at one-channel scale. -/
private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]

private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.cmask; simp only [Scale.B_eq]
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]

/-- Net comparison including packet aspect loss and full leg costs. -/
private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]

variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus

private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

private theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

/-- The tail-saving interface of Section 12.1. -/
theorem tailSpec : TailSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))

end OAI.NumberTheory.ABC.Cost

end
end
