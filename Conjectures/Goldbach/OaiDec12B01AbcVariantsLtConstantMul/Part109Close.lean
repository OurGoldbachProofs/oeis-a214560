import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part031Geometry
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part065Convex
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part081Upgrade
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part087Descent
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part094Admissible
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part106Obstruction

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Score
section

/-!
# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology

/-- Parameters setting the stage for the product formula inequality at a number field:
a cold price with the height property, a finite set of finite places,
and a positive thermal parameter. -/
structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable (C : Setting K)

section
variable (v : C.s)

lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)

/-- The absolute value at a selected place, raised to the thermal parameter. -/
def av : AbsoluteValue K ℝ := {
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne'], add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)
}

lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl

lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v

private lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]

end

/-- Our compact point space. -/
abbrev Space := (v : C.s) → Points C.H (C.av v)

variable {X Y : Type} [Finite X] [Finite Y]

/-- The gap between a local price and H on a test tensor.
Nonpositive for integral tests; we will use this on wires. -/
def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T

/-- Weighted sum of local price gaps at our finite places. -/
def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p

/-- The balance plus arch contribution (the product formula quantity). -/
def score (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  C.balance L T p + C.t * Price.arch T

lemma continuous_balance (L : Layout Plane X) (T) : Continuous (C.balance L T) := by
  unfold balance gap
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (((FlexPrice.continuous_real L T).comp (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)

lemma continuous_score (L : Layout Plane X) (T) : Continuous (C.score L T) :=
  (C.continuous_balance ..).add continuous_const

lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

/-- Scores for nonzero integral test tensors, an additive monoid. -/
def scores : AddSubmonoid (C.Space → ℝ) := {
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}, add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
    funext p
    rw [score, Price.arch_unit, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero]
}

lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩

/-- Each score is nonnegative somewhere. This is the one application of height. -/
theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  -- Height applies simultaneously at all selected places.
  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection
section

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

structure ScoreSystem (A : Type*) [AddCommMonoid A] (X : Type*) where
  shift : A → X → X
  base (x) : shift 0 x = x
  compose (a b x) : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid (X → ℝ)
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x

namespace ScoreSystem

variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)

/-- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def ScoreApprox (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)

lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, f, h, fun x => by simp [E.base, he.le]⟩

lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox (f + g) := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ (half_pos he)
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ (half_pos he)
  refine ⟨I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    (∑ j, F ∘ E.shift (b j)) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      (E.score.sum_mem fun _ _ => E.stable hG _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  refine (add_le_add (Finset.sum_le_sum fun _ _ => fF _) (Finset.sum_le_sum fun _ _ => gG _)).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← E.compose, ← E.compose, add_comm (b j) (a i)]
  exact le_of_eq (by ring)

variable [TopologicalSpace X] [CompactSpace X]

lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  refine ⟨x, ?_⟩
  by_contra! h
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) (by linarith)
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge (hz.trans (hgf z))
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith

/-- Spendable, continuous, nonpositive. -/
def penalties (E : ScoreSystem A X) : AddSubmonoid (X → ℝ) := {
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩, add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) (hg.2.2 x)⟩
}

theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties) : Set X := {x | 0 ≤ f x + p.1 x}
  have htc (p) : IsClosed (t p) := isClosed_le continuous_const (cf.add p.property.2.1)
  have hd : Directed (· ⊇ ·) t := by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
    (fun p => E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
    (fun p => (htc p).isCompact) htc
  have h (g) (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  refine ⟨x, by simpa using h _ E.penalties.zero_mem, fun g hg => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (f x / -g x)
  rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
  have := h _ (E.penalties.nsmul_mem hg n)
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  linarith

end ScoreSystem

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire
section

/-!
# Wire calibration by concatenation

Given a test tensor, we select a point winning on it (the product
formula inequality) while simultaneously attaining the correct
prices on **all wires**, at all places under consideration.

Use the spending trick of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection`.
We have a compact point space and a family of winning-somewhere
scores, both equipped with translation actions. To select such a
point, it suffices to check that the (nonpositive) balance of a wire
is spendable: some sum of translates dominates a score, with
error arbitrarily small per term. Indeed take n copies exactly
end-to-end; the sum dominates the balance of one long wire
because of concatenation and additivity of distance. To pay also
for its archimedean contribution to the score is a bounded
additional cost (independent of n).

Our point transition here differs from using a single
translation-invariant local price; we use an entire compact space
of candidates acted on by all translations.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K]

lemma wire_ne_zero (X : Type) [Finite X] [Nonempty X] :
    wire X K ≠ 0 :=
  Schanuel.TensorPrice.Raw.obj_ne.mp (Schanuel.TensorPrice.Raw.edge_ne K () () X)

namespace FlexPrice

variable {S R : Type} {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

/-- Pull back a flexible price along a function on sites. -/
def onSites (f : R → S) : FlexPrice R v where
  val L T := p.val (L.map f) T
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M T U := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c T := p.val_smul ..
  mono_kernel hk hi he := p.mono_kernel (by rw [← Layout.map_prod]; exact hk.map f) hi he

/-- Concatenating wires. -/
lemma wire_triangle (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    p.real (Layout.wire a c X) (wire X K) ≤
      p.real (Layout.wire a b X) (wire X K) + p.real (Layout.wire b c X) (wire X K) := by
  classical
  let := Fintype.ofFinite X
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  simp only [← p.val_eq_real _ (wire_ne_zero X), ← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom b X)
    (fun ((x, z), y) => ((x, y), (y, z))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.2, h.1.2⟩) (Layout.pure_const ..)
    (by simp) (by simp [wire])

end FlexPrice

namespace Envelope

variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}

private lemma admissible_shift {p : FlexPrice Plane v} (hp : Admissible H p)
    (z : Plane) : Admissible H (p.onSites (· + z)) := by
  apply admissible_of_crude
  · intro X _ L T
    rw [← H.val_translation L T z]
    exact hp.1 (L.map _) T
  · intro s hs
    let t := s.image (· + z)
    have ht : t.Nonempty := hs.image _
    apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
    intro X I _ _ L hL T
    have hl : (L.map (· + z)).supp ⊆ t := by
      rw [Layout.supp_map]
      exact fun _ ⟨_, hx, he⟩ => Finset.mem_image.mpr ⟨_, hL hx, he⟩
    exact hp.2 t ht hl T

/-- Wire prices are attained in full. -/
def WireTight (H : ColdPrice K) (p : FlexPrice Plane v) : Prop :=
  ∀ (a b : Plane) (X : Type) [Finite X] [Nonempty X],
    p.val (Layout.wire a b X) (wire X K) = H.val (Layout.wire a b X) (wire X K)

lemma val_wire (H : ColdPrice K) (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    H.val (Layout.wire a b X) (wire X K) = ↑(dist a b * Real.log (Nat.card X)) := by
  rw [H.val_wire, Flat.Cap.width_pair]

namespace Setting

open Schanuel.ThermalPrice

variable [NumberField K] (C : Setting K) {X : Type} [Finite X]

private def shift (z : Plane) (p : C.Space) : C.Space :=
  fun v => ⟨(p v).val.onSites (· + z), admissible_shift (p v).property z⟩

private lemma balance_shift (L : Layout Plane X) (T : X → K) (p : C.Space) (z : Plane) :
    C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p := by
  unfold balance gap
  rw [C.H.translation]
  rfl

private def scoreSystem : ScoreSystem Plane C.Space where
  shift := C.shift
  base p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, show (fun x : Plane => x) = id from rfl,
      Layout.map_id]
  compose a b p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, ← Layout.map_comp,
      Function.comp_def, add_assoc]
  score := C.scores
  stable hf z := by
    obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
    refine ⟨X, inferInstance, L.map (· + z), T, hT, ht, ?_⟩
    funext p
    rw [Function.comp_apply, score, score, C.balance_shift]
  win := C.win

variable (X) [Nonempty X]

private lemma wire_nonpos (a b : Plane) (p : C.Space) (v : C.s) :
    C.gap (Layout.wire a b X) (wire X K) v p ≤ 0 := by
  unfold gap
  rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
    ← C.H.val_eq_real _ (wire_ne_zero X)]
  exact upper (p v).property.1 _ fun _ => by unfold wire; split <;> simp

private abbrev wireBal (a b : Plane) := C.balance (Layout.wire a b X) (wire X K)

private lemma wireBal_nonpos (a b : Plane) (p : C.Space) : C.wireBal X a b p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos
    (Arith.Place.weight_pos _).le (C.wire_nonpos ..)

private lemma wire_triangle {a b c : Plane} (h : dist a c = dist a b + dist b c)
    (p : C.Space) :
    C.wireBal X a c p ≤ C.wireBal X a b p + C.wireBal X b c p := by
  have he (x y : Plane) : C.H.real (Layout.wire x y X) (wire X K) =
      dist x y * Real.log (Nat.card X) := by rw [FlexPrice.real, val_wire]; rfl
  unfold wireBal balance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
  unfold gap
  rw [he, he, he, h, add_mul, ← add_sub_add_comm]
  exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl

private lemma wire_chain (a d : Plane) (p : C.Space) (n : ℕ) :
    C.wireBal X a (a + n • d) p ≤
      ∑ i : Fin n, C.wireBal X a (a + d) (C.shift (i.val • d) p) := by
  induction n with
  | zero => rw [Fintype.sum_empty]; exact C.wireBal_nonpos ..
  | succ n ih =>
    have he : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul']; abel
    have h : dist a (a + (n + 1) • d) =
        dist a (a + n • d) + dist (a + n • d) (a + (n + 1) • d) := by
      have hnorm (m : ℕ) : ‖m • d‖ = m * ‖d‖ := by
        simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
      rw [dist_self_add_right, dist_self_add_right, ← he, dist_add_right, dist_self_add_right,
        hnorm, hnorm]
      push_cast
      rw [add_mul, one_mul]
    rw [Fin.sum_univ_castSucc]
    refine (C.wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
    unfold wireBal
    rw [C.balance_shift]
    simp [Layout.wire, he]

private lemma wire_penalty (a b : Plane) :
    C.wireBal X a b ∈ C.scoreSystem.penalties := by
  refine ⟨?_, C.continuous_balance .., C.wireBal_nonpos X a b⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨_, (add_sub_cancel a b).symm⟩
  intro ε hε
  obtain ⟨n, hn, h⟩ := exists_nat_gt (max 0 (C.t * Price.arch (wire X K) / ε))
    |>.imp (fun _ hn => max_lt_iff.mp hn)
  have : NeZero n := ⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, (fun i => i.val • d), _,
    C.score_mem (Layout.wire a (a + n • d) X) (wire_ne_zero X) ?_, fun p => ?_⟩
  · intro x
    unfold wire
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add (C.wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le

/-- Win on a test while simultaneously attaining wire prices. -/
theorem exists_wire_tight {Y : Type} [Finite Y] (L : Layout Plane Y)
    {T : Y → K} (hT : T ≠ 0) (ht : ∀ y, IsIntegral ℤ (T y)) :
    ∃ p : C.Space, 0 ≤ C.score L T p ∧ ∀ v, WireTight C.H (p v).val := by
  obtain ⟨p, hp, sat⟩ := C.scoreSystem.saturate (C.continuous_score L T)
    (C.scoreSystem.score_approx (C.score_mem L hT ht))
  refine ⟨p, hp, fun v a b J _ _ => ?_⟩
  rw [(p v).val.val_eq_real _ (wire_ne_zero J), C.H.val_eq_real _ (wire_ne_zero J),
    WithBot.coe_eq_coe]
  have h := sat _ (C.wire_penalty J a b)
  unfold wireBal balance at h
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.wire_nonpos ..))] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
    v.val.place.weight_pos.ne')

end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Relay
section

/-!
# From wire tightness to shared-label tightness

Use the planar geometry relay construction of
`OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade` (also the source of some of the code).
These relays have controlled TP cost for their kernels. As the
kernel entries are integers, they are both defined over our subfield
and locally integral; hence for a price below cost we have
`p(kernel) ≤ H(kernel) ≤ TP bound`.

The relays imply (for wire-tight prices) that the slack of a shared
label cannot decrease along a cap chain. By the planar geometry, it
can then be bounded above by the slack of a wire plus arbitrarily
little, as in the cited file.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap

variable {K : Subfield ℂ} {H : ColdPrice K} {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}

private lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- A complex tensor is defined over K with given price (in bits). -/
private def Priced (p : FlexPrice Plane v) (A : Reso) (x : ℝ) : Prop :=
  ∃ T : A.X → K, (∀ i, K.subtype (T i) = A.T i) ∧ p.val A.L T = ↑(x * Real.log 2)

variable {A B : Reso} {x y : ℝ}

private lemma Priced.mul (h : Priced p A x) (g : Priced p B y) :
    Priced p (A.mul B) (x + y) := by
  obtain ⟨T, ht, hx⟩ := h
  obtain ⟨U, hu, hy⟩ := g
  unfold Reso.mul
  refine ⟨tmul T U, fun i => ?_, ?_⟩
  · simp only [tmul_apply, map_mul, ht, hu]
  · dsimp only
    rw [p.val_tmul, hx, hy, add_mul, WithBot.coe_add]

private lemma Priced.pow (h : Priced p A x) (n : ℕ) : Priced p (A.pow n) (x * n) := by
  obtain ⟨T, ht, hx⟩ := h
  refine ⟨tpow T n, fun i => ?_, ?_⟩
  · change (Fin n → A.X) at i
    change K.subtype (tpow T n i) = tpow A.T n i
    simp only [tpow_apply, map_prod, ht]
  · change p.val (A.L.pow n) _ = _
    rw [p.val_tpow, hx, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_comm x (n : ℝ), mul_assoc]

private lemma relay_le (htp : H.tpUpper) (hp : BelowCost H p)
    (ha : Priced p A x) (hb : Priced p B y)
    {r b : ℝ} (h : A.Gives B r b) : y ≤ x + r := by
  obtain ⟨T, ht, hx⟩ := ha
  obtain ⟨U, hu, hy⟩ := hb
  obtain ⟨R⟩ := h
  choose f hf using fun i => (show ∃ n : ℤ, (n : ℂ) = R.k i from R.int i)
  let k := fun i => (f i : K)
  have hk (i) : K.subtype (k i) = R.k i := (map_intCast _ _).trans (hf i)
  have hk_le : p.val (A.L.prod B.L) k ≤ ↑(r * Real.log 2) := by
    have hi (i) : v (k i) ≤ 1 := p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)
    refine (upper hp _ hi).trans (htp ?_)
    rw [show K.subtype ∘ k = R.k from funext hk]
    exact R.budget
  rw [← mul_le_mul_iff_left₀ log_two, add_mul, ← WithBot.coe_le_coe,
    WithBot.coe_add, ← hx, ← hy]
  refine le_trans ?_ (add_le_add le_rfl hk_le)
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract A.L (fun z => (z.2, z.2, z.1)) (fun _ => 1)
    (fun _ _ _ e => ⟨e.2, e.2, e.1⟩) (Layout.pure_const ..) (by simp) (fun y => ?_)
  apply K.subtype.injective
  simp only [mul_one, tmul_apply, map_sum, map_mul, ht, hk, hu, R.send]

variable (I : Type) [Fintype I] [Nonempty I] {s t : Finset Plane}

private def price (p : FlexPrice Plane v) (s : Finset Plane) : ℝ :=
  p.real (sh s I) (shared s I K) / Real.log 2

private lemma price_val (p : FlexPrice Plane v) (s : Finset Plane) :
    p.val (sh s I) (shared s I K) = ↑(price I p s * Real.log 2) := by
  rw [price, div_mul_cancel₀ _ log_two.ne']
  apply p.val_eq_real _ (Function.ne_iff.mpr ⟨(fun _ => Classical.arbitrary I), ?_⟩)
  simp [shared]

private lemma label_priced (p : FlexPrice Plane v) (s : Finset Plane) :
    Priced p (label s I) (price I p s) :=
  ⟨_, fun i => by simp [label, shared, apply_ite K.subtype], price_val I p s⟩

omit [Nonempty I] in
private lemma bits_mul : bits I * Real.log 2 = Real.log (Fintype.card I) := by
  rw [bits_eq, Real.logb, div_mul_cancel₀ _ log_two.ne']

private lemma edge_priced (hw : WireTight H p) (a b : Plane) :
    Priced p (edge a b I) (dist a b * bits I) := by
  refine ⟨wire I K, fun i => ?_, ?_⟩
  · simp [edge, wire, apply_ite K.subtype]
  · unfold edge
    dsimp only
    rw [hw, val_wire, mul_assoc, bits_mul, Nat.card_eq_fintype_card]

private def slack (p : FlexPrice Plane v) (s : Finset Plane) :=
  width s * bits I - price I p s

variable (htp : H.tpUpper) (hp : BelowCost H p) (hw : WireTight H p)
include htp hp hw

-- Along a step, the cap relay cost (up to ε per copy) is
-- the nominal increase in label price plus the wire price.
-- Since the output wire price is attained, the actual
-- increase in label price can then be bounded by the nominal one.
private lemma slack_chain {k : ℕ} (h : Chain s t k) :
    slack I p s ≤ slack I p t := by
  induction h with
  | refl => exact le_rfl
  | @cons s t _ a b _ _ step _ ih =>
    apply le_trans _ ih
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨n, hn, relay⟩ := ((Filter.eventually_gt_atTop 0).and (step.relay I he)).exists
    have hb := relay_le htp hp ((label_priced I p s).pow n)
      (((label_priced I p t).pow n).mul ((edge_priced I hw a b).pow n)) relay
    rw [← add_mul, ← add_mul, mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at hb
    unfold slack
    linear_combination hb - bits I * step.exact_gain

/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) := by
  change _ ≤ p.val (sh s I) _
  rw [price_val, ← bits_mul, ← mul_assoc, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two]
  change width s * bits I ≤ price I p s
  -- Grow s to u including two sufficiently far opposite points.
  -- Dropping to a wire between those points shows slack at u is small.
  suffices slack I p s ≤ 0 from sub_nonpos.mp this
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hu⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  change width u ≤ _ at hu
  have c₁ : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c₂ : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    intro x hx
    rw [norm_neg]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    exact (hz x hx).le
  refine (slack_chain I htp hp hw c₁).trans ((slack_chain I htp hp hw c₂).trans ?_)
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Reso.Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have hl := relay_le htp hp (label_priced I p u) (edge_priced I hw (-z) z) drop
  unfold slack
  linarith only [mul_le_mul_of_nonneg_right hu hb, hl, he, hm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
section

/-!
# Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

/-- Wire-tight admissible prices have the full direct sum law. -/
private def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

private def Setting.samples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

/-- Product formula from height and TP upper bound. -/
theorem thermalize (H : ColdPrice K) (height : H.height) (htp : H.tpUpper) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨C.samples htp p hw, hp⟩

/-- Existence of a cold price with the product formula inequality,
for each number field in ℂ containing `i`, from the height input. -/
theorem localProductFormula_of_height (h : Price.HeightInput) : Price.LocalProductFormula := by
  intro K _ hI
  obtain ⟨H, height, htp⟩ := h K hI
  exact ⟨H, thermalize H height htp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

end
end
