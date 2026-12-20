import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part019Defs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part031Geometry
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part046NFLaws
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part079StackBoundApply
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Cost.FinalSelect
section

/-!
# Picking a residue for activation

All dimensions that depend on the prime are polynomially bounded.
Consequently, given:

* a fixed integral tensor (later the focus of the activation),
* any fixed price width budget,

we can simultaneously

* decode,
* have price recovery on this tensor when combined with a wire of
  dimension `(#B)^n`, and
* have the midpoint price rule available on the error tensor
  `tailTensor`.

This only involves two size estimates. No bounds are needed on
the dimensions of intermediate restrictions etc.
-/

section

namespace OAI.NumberTheory.ABC.Cost.Data

open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Tensor Filter

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

theorem select_residue (hd : d.Decodable)
    {H : ColdPrice K} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 K) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H r.red L F ∧
      Nat.card X * Nat.card (Fin σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := σ.N * (Nat.card d.D ^ σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  obtain ⟨R, hR⟩ := recov r.red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p, hp, r, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ σ.n * Nat.card r.V ^ σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^σ.n * (p ^ e)^σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

end OAI.NumberTheory.ABC.Cost.Data

end
end

-- OAI.NumberTheory.ABC.Cost.Geometry
section

/-!
# Price widths (ABC §§11–12)

We get exact width increment when adding L to A,M,T. We will pay this
full increment for copying from A,M to L, so the available bonus after
paying is exactly the triangle width of A,M,T.

The manuscript (§11) takes horizontal LM length `1/100`, bounds how
far L is from AM using a detour-length inequality, and pays twice this
increment (the detour length itself). Here the sharpened copying
argument (see `Copy`) lets us use length 1.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Scene

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Flat Cap
open scoped RealInnerProductSpace

variable (s : Scene)

/-- Denote by h_S the support function of S. We have
`h_LAMT + h_AM = h_TAM + h_LAM`: in directions with nonnegative
horizontal coordinate, L is dominated by M; for nonpositive
horizontal coordinate, T is dominated by A. -/
private lemma support_identity (v : Plane) :
    Cap.support s.sites v + Cap.support {s.A, s.M} v =
    Cap.support {s.A, s.M, s.T} v + Cap.support {s.A, s.M, s.L} v := by
  rw [show s.sites = {s.L, s.T, s.A, s.M} by ext; simp [sites]; tauto]
  rw [show ({s.A, s.M, s.T} : Finset Plane) = {s.T, s.A, s.M} by ext; simp; tauto]
  rw [show ({s.A, s.M, s.L} : Finset Plane) = {s.L, s.A, s.M} by ext; simp; tauto]
  rw [ins (Finset.insert_nonempty ..), ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
  rcases le_total 0 (v 0) with hv|hv
  · have hl : ⟪s.L, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.M ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [L, M, pt, PiLp.inner_apply, Fin.sum_univ_two, hv]
    rw [max_eq_right (hl.trans (le_max_right ..)), max_eq_right hl]
  · have ht : ⟪s.T, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.A ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [T, A, pt, PiLp.inner_apply, Fin.sum_univ_two]
      linarith only [hv, mul_nonpos_of_nonpos_of_nonneg hv (zero_le_one.trans s.gone)]
    rw [max_eq_right ht, add_comm]

private lemma width_identity :
    width s.sites + dist s.A s.M =
    width {s.A, s.M, s.T} + width {s.A, s.M, s.L} := by
  rw [← width_pair, width_eq, width_eq, width_eq, width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall (support_identity s)))

/-- Adding L to A,M,T gains the semiperimeter increment
along AM. -/
lemma width_increment :
    width s.sites = width {s.A, s.M, s.T} +
      (dist s.A s.L + dist s.M s.L - dist s.A s.M) / 2 := by
  linarith only [s.width_identity, dist_comm s.L s.A,
    show width {s.A, s.M, s.L} = (dist s.A s.M + dist s.M s.L + dist s.L s.A) / 2
      from width_triangle ..]

lemma width_eq_perimeter :
    width s.sites = (dist s.A s.L + 1 + dist s.M s.T + dist s.A s.T) / 2 := by
  rw [width_increment, width_triangle, perim3, dist_comm s.M s.L,
      dist_comm s.T s.A, dist_LM]
  ring

/-- Full width upper bound, sufficient for coarse sum losses. -/
lemma width_upper : width s.sites ≤ dist s.A s.T + s.t ^ 2 := by
  rw [width_eq_perimeter, dist_AT]
  linarith only [s.al.2, s.mt', sq_nonneg s.t,
    mul_le_mul_of_nonneg_left s.gone s.mt.1]

/-- Partial bonus coefficient lower bound; the excess over AT
is crucial. -/
lemma width_lower :
    dist s.A s.T + s.t ^ 2 / 10 ≤ width {s.A, s.M, s.T} := by
  rw [width_triangle, perim3, dist_comm s.T s.A, dist_AT]
  linarith only [s.mt.1, s.am]

end OAI.NumberTheory.ABC.Cost.Scene

end
end

-- OAI.NumberTheory.ABC.Cost.MarkedTools
section

/-!
# Tools for pricing marked tensors

Three short tools independent of the specific geometry:

* pigeonhole an index with tiny price increment;
* bound entry absolute values using the distinguished position;
* bound price using a single local restriction.
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Finset
open Real (exp)

lemma markedTensor_pigeonhole {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : exp (1000*x) ≤ N)
    (f : ℕ → ℝ) (hf : f N - f 1 ≤ 100*x) :
    ∃ i : Fin N, 1 ≤ i.val ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ 2 * exp (100*x) →
      k * f (i.val+1) ≤ k * f i.val + 1 := by
  have hnx : (1 : ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith : 0 < 1000*x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn : 1 < N := by exact_mod_cast hnx
  have hxp : 1 ≤ exp (100*x) := Real.one_le_exp (by linarith)
  have h : (∑ i ∈ Ico 1 N, 2 * exp (100*x) * (f (i+1) - f i)) ≤
      ∑ _i ∈ Ico 1 N, (1 : ℝ) := by
    rw [← mul_sum, sum_Ico_sub _ hn.le, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub hn.le, Nat.cast_one]
    calc
      _ ≤ 2 * exp (100*x) * (100*x) := by gcongr
      _ = (200*x + 1) * exp (100*x) - exp (100*x) := by ring
      _ ≤ exp (900*x) * exp (100*x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add, show 900*x + 100*x = 1000*x by ring]
        gcongr
  obtain ⟨i,hi,hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip,hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i+1) - f i) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one

variable {K X : Type} [Field K]

/-- Multiplicative absolute-value bound on a marked tensor entry:
the single distinguished factor plus at most `m` old factors. -/
lemma markedTensor_abv {v : AbsoluteValue K ℝ} (m : ℕ) {U C : X → K} {e c : ℝ}
    (he : 0 ≤ e) (hU : ∀ x, v (U x) ≤ exp e)
    (hC : ∀ x, v (C x) ≤ exp c) (z : Fin m × (Fin m → X)) :
    v (markedTensor m U C z) ≤ exp (c + m * e) := by
  rcases z with ⟨k,x⟩
  rw [markedTensor_eq_mul_prod_erase, map_mul, map_prod, Real.exp_add]
  refine mul_le_mul (hC _) ?_ (prod_nonneg fun _ _ => v.nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∏ _j ∈ univ.erase k, exp e :=
      prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => hU _)
    _ = exp ((univ.erase k).card * e) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      gcongr
      exact (card_erase_le ..).trans_eq (by simp)

/-- If both available factors can be selected from a common tensor
by a *single* local pull, using a binary flag at the tagged site,
then a marked tensor costs no more than m copies of that tensor.
Here `true` selects the distinguished factor.
-/
lemma markedTensor_price_le [Finite X]
    (H : ColdPrice K) (m : ℕ) (L : Layout Plane X) (M : Plane)
    (T U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = T (f (false,x)))
    (hC : ∀ x, C x = T (f (true,x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑((m : ℝ) * H.real L T) := by
  calc
    _ ≤ H.val (L.pow m) (tpow T m) := by
      refine H.val_le_of_pull (f := fun (k,x) j => f (decide (j = k), x j)) ?_ ?_
      · rintro a ⟨k,x⟩ ⟨k',x'⟩ ⟨hk,hx⟩ j
        exact hf a ⟨fun e => congrArg (fun i => decide (j = i)) (hk e), hx j⟩
      · rintro ⟨k,x⟩
        exact prod_congr rfl (fun j _ => by
          by_cases hj : j = k <;> simp [hj, hU, hC])
    _ = m • H.val L T := H.val_tpow L T m
    _ ≤ _ := by
      rw [← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (H.val_le_real L T) m

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.FinalNumbers
section

/-!
# The contradiction in numbers

Set Δ = n S^120. All comparisons of costs will be relative to the
following reference level:
stack benchmark P + packet-wire cost + wire cost AT * log m
(m distinguished-position choices).

* Ideal: loss ≤ 3Δ on stack, gain ≥ 10Δ from the AMT bonus over
  wire cost.
* Actual test: no loss on stack, additional wire cost ≤ Δ (ambient
  space instead of packet).
* Errors: saving n S^180 overwhelms even paying for m at full width
  instead of AT.
* Marked tensor fee, binary sums and recovery toll: small.
-/

namespace OAI.NumberTheory.ABC.Cost.Final

open OAI.NumberTheory.Transcendence.Tensor Real

variable (σ : Scale)

private lemma one : 1 ≤ (((σ.n : ℝ) * σ.S ^ 120)) :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) (one_le_pow₀ σ.one_le_S)

private lemma span : (dist σ.scene.A σ.scene.T) + 2 ≤ σ.S ^ 21 := by
  rw [Scene.dist_AT]
  calc
    _ ≤ 5 * σ.scene.g := by linarith only [σ.scene.gone]
    _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)

lemma width : (Flat.width σ.scene.sites) + 1 ≤ σ.S ^ 21 := by
  have : σ.scene.t ^ 2 ≤ 1 := by
    nlinarith only [σ.scene.th.1, σ.scene.th.2]
  linear_combination σ.scene.width_upper + this + span σ

private lemma fee : markingCost σ ≤ 2 * (((σ.n : ℝ) * σ.S ^ 120)) := by
  have := σ.one_le_S
  rw [markingCost, Scale.zeta, one_div, div_inv_eq_mul, two_mul]
  refine add_le_add (one σ) ?_
  calc
    _ ≤ σ.S ^ 21 * 300 * σ.S := by gcongr; exact width σ
    _ = 300 * σ.S ^ 22 := by ring
    _ ≤ σ.S ^ 120 := σ.mul_power_le (by norm_num) (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

private lemma bit : (Flat.width σ.scene.sites) * log 2 ≤ (((σ.n : ℝ) * σ.S ^ 120)) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * 1 := mul_le_mul
      (by linarith only [width σ])
      (by linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
      (log_nonneg (by norm_num)) (by positivity)
    _ ≤ σ.S ^ 120 := by rw [mul_one]; gcongr; decide
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

/-- Wire premium. -/
private lemma premium : (dist σ.scene.A σ.scene.T) * (σ.n * σ.S ^ 5) ≤ (((σ.n : ℝ) * σ.S ^ 120)) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * (σ.n * σ.S ^ 5) := by gcongr; linarith only [span σ]
    _ = σ.n * σ.S ^ 26 := by ring
    _ ≤ (((σ.n : ℝ) * σ.S ^ 120)) := by gcongr; decide

set_option maxRecDepth 5000 in
private lemma rate : σ.scene.t ^ 2 * σ.B = σ.S ^ 120 := by
  have := σ.S_pos
  rw [Scale.B_eq]; change (1 / σ.S ^ 40) ^ 2 * σ.S ^ 200 = _
  field_simp

/-- Ideal gain at m = mstar. -/
private lemma gain :
    (dist σ.scene.A σ.scene.T) * log σ.mstar + 10 * (((σ.n : ℝ) * σ.S ^ 120)) ≤ Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  linear_combination
    log σ.mstar * σ.scene.width_lower +
    (σ.scene.t ^ 2 / 10) * σ.le_log_mstar -
    10 * (σ.n : ℝ) * rate σ

/-- Cost of paying full width at m = mstar. -/
private lemma full : (Flat.width σ.scene.sites) * log σ.mstar ≤ (dist σ.scene.A σ.scene.T) * log σ.mstar + σ.n * σ.S ^ 180 := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  have small : 101 * σ.S ^ 120 ≤ σ.S ^ 180 := σ.mul_power_le (by norm_num) (by decide)
  linear_combination
    log σ.mstar * σ.scene.width_upper +
    σ.scene.t ^ 2 * σ.log_mstar_le +
    101 * (σ.n : ℝ) * rate σ + (σ.n : ℝ) * small

set_option maxRecDepth 5000 in
/-- Activation gives the opposite (weak) inequality. Here b and v
stand for log packet and log ambient dimensions respectively. -/
theorem mismatch {u P v b : ℝ} (hu : u ≤ P) (hv : v ≤ σ.n * σ.S ^ 5 + b) :
    markingCost σ +
        max
          (u + (dist σ.scene.A σ.scene.T) * log σ.mstar + (dist σ.scene.A σ.scene.T) * v)
          (P + (dist σ.scene.A σ.scene.T) * b - σ.n * σ.S ^ 180 + (Flat.width σ.scene.sites) * (log σ.mstar + log 2)) +
        2 * (Flat.width σ.scene.sites) * log 2 + 1 <
      P - 3 * σ.n * σ.S ^ 120 +
        Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar + (dist σ.scene.A σ.scene.T) * b := by
  have upper :
      max
        (u + (dist σ.scene.A σ.scene.T) * log σ.mstar + (dist σ.scene.A σ.scene.T) * v)
        (P + (dist σ.scene.A σ.scene.T) * b - σ.n * σ.S ^ 180 + (Flat.width σ.scene.sites) * (log σ.mstar + log 2)) ≤
      P + (dist σ.scene.A σ.scene.T) * b + (dist σ.scene.A σ.scene.T) * log σ.mstar + (((σ.n : ℝ) * σ.S ^ 120)) :=
    max_le
      (by linear_combination hu + (dist σ.scene.A σ.scene.T) * hv + premium σ)
      (by linear_combination full σ + bit σ)
  have gap : 0 < (((σ.n : ℝ) * σ.S ^ 120)) := zero_lt_one.trans_le (one σ)
  linear_combination fee σ + upper + 2 * bit σ + one σ + gap + gain σ

end OAI.NumberTheory.ABC.Cost.Final

namespace OAI.NumberTheory.ABC.Cost

/-- A price range of at most `3 * σ.n * σ.S ^ 120` forces a small increment.
Apply the classical pigeonhole estimate to twice the price. -/
lemma small_step {σ : Scale} (f : ℕ → ℝ)
    (bd : f σ.N - f 1 ≤ 3 * σ.n * σ.S ^ 120) :
    ∃ i : Fin σ.N, 1 ≤ i.val ∧ f (i.val + 1) ≤ f i.val + 1 / (2 * σ.mstar) := by
  have hs := σ.one_le_S
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  obtain ⟨i, hi, step⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j => 2 * f j) (by
      calc
        _ ≤ 6 * σ.n * σ.S ^ 120 := by linear_combination 2 * bd
        _ ≤ 100 * (σ.n * σ.B) := by rw [← mul_assoc]; rw [Scale.B_eq];  gcongr <;> norm_num)
  specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le)
  refine ⟨i, hi, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination step

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.Switch
section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Flat.Cap Filter Topology
open Real (log)
open scoped Classical

variable {K X I : Type} [Field K] [Finite X] [Fintype I] [DecidableEq I]
  {v : AbsoluteValue K ℝ} (p : PlanePrice v)
  {L : Layout Plane X} {a b c : Plane}

/-- The basic restriction: adjoining the two wires estimates the
filtered tensor times an independent shared catalyst label. -/
private lemma switch
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0)
    {J : Finset ℕ} (hJ : J ⊆ Finset.range (Fintype.card I)) (free : ThreeAPFree (J : Set ℕ)) :
    let W := Fin (3 * Fintype.card I)
    p.val L U + p.val (Layout.shared ![a, b, c] J) (shared (Fin 3) J K) ≤
    p.val L T + (p.val (Layout.wire a c W) (wire W K) +
      p.val (Layout.wire b c W) (wire W K)) := by
  intro W
  let e := Fintype.equivFin I
  have bound (j : J) := Finset.mem_range.mp (hJ j.property)
  let m (x : I) (j : J) : W := ⟨(e x).val + j.val, by have := bound j; omega⟩
  let n (x : I) (j : J) : W := ⟨(e x).val + 2 * j.val, by have := bound j; omega⟩
  have match_iff (x y : I) (j : Fin 3 → J) :
      (m x (j 0) = m y (j 2) ∧ n x (j 1) = n y (j 2)) ↔ x = y ∧ ∀ a b, j a = j b := by
    constructor
    · simp only [m, n, W, Fin.mk.injEq]
      rintro ⟨hm, hn⟩
      have hj := free (j 0).property (j 1).property (j 2).property (by omega)
      have all (a) : j a = j 0 := by
        apply Subtype.ext
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
      exact ⟨e.injective (Fin.ext (by omega)), fun a b => (all a).trans (all b).symm⟩
    · rintro ⟨rfl, hj⟩
      rw [hj 0 2, hj 1 2]
      exact ⟨rfl, rfl⟩
  -- Decode output indices into the input indices (coordinate restriction).
  let pull (z : X × (Fin 3 → J)) := (z.1,
    (m (f z.1) (z.2 0), m (h z.1) (z.2 2)),
    (n (g z.1) (z.2 1), n (h z.1) (z.2 2)))
  simp only [← p.val_tmul]
  refine p.val_le_of_pull (f := pull) ?_ ?_
  · rintro s x y ⟨hxy, hj⟩
    refine ⟨hxy, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro rfl; exact congrArg₂ m (hf _ _ hxy) (hj 0 rfl)
    · rintro rfl; exact congrArg₂ m (hh _ _ hxy) (hj 2 rfl)
    · rintro rfl; exact congrArg₂ n (hg _ _ hxy) (hj 1 rfl)
    · rintro rfl; exact congrArg₂ n (hh _ _ hxy) (hj 2 rfl)
  · rintro ⟨x, j⟩
    by_cases hx : T x = 0
    · simp [pull, hU, hx]
    · simp only [tmul_apply, pull, hU, shared, wire, ← he x hx,
        mul_ite, mul_one, mul_zero, ← ite_and]
      exact if_congr (and_comm.trans ((match_iff _ _ _).symm.trans and_comm)) rfl rfl

variable [Nonempty I]

private lemma switch_estimate
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0) :
    let r := log (Fintype.card I)
    let w := Flat.width {a, b, c}
    p.val L U + (↑(w * (r - 4 * √r)) : WithBot ℝ) ≤
    p.val L T + (↑((dist a c + dist b c) * (log 3 + r)) : WithBot ℝ) := by
  intro r w
  obtain ⟨J, hJ, card, free⟩ := rothNumberNat_spec (Fintype.card I)
  have bound : (Fintype.card I : ℝ) * Real.exp (-4 * √r) ≤ J.card :=
    card ▸ Behrend.roth_lower_bound
  have hpos : 0 < (J.card : ℝ) := lt_of_lt_of_le (by positivity) bound
  have lower : r - 4 * √r ≤ log J.card := by
    have := Real.log_le_log (by positivity) bound
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp, neg_mul] at this
  have : Nonempty (J : Type) :=
    (Finset.card_pos.mp (by exact_mod_cast hpos)).to_subtype
  refine le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_left lower (p.width_nonneg _ (by simp))))) ?_
  have img : Finset.univ.image ![a, b, c] = {a, b, c} := by simp [Fin.univ_succ]
  have : NeZero (3 * Fintype.card I) := ⟨by positivity⟩
  have sw := switch p hf hg hh he hU hJ free
  dsimp only at sw
  rw [p.val_shared, p.val_wire, p.val_wire, img, width_pair, width_pair,
      ← WithBot.coe_add, ← add_mul] at sw
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (by positivity : (Fintype.card I : ℝ) ≠ 0)] using sw

private lemma sublinear {x A B : ℝ} (h : ∀ n : ℕ, n * x ≤ A + B * √(n : ℝ)) :
    x ≤ 0 := by
  have ha : Tendsto (fun n : ℕ => A / n + B / √(n : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A)).div_atTop tendsto_natCast_atTop_atTop).add
      ((tendsto_const_nhds (x := B)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine ge_of_tendsto ha ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show B / √(n : ℝ) = B * √n / n by
    rw [div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, ← sq, Real.sq_sqrt (by positivity)],
    ← add_div, le_div_iff₀' (by positivity)]
  exact h n

/-- Cost of imposing an equality `f = h` on an array, where label `f`
is available at two sites `a,b` on its support, and label `h` is at site `c`.

In particular one can adjoin a dummy leg at `c` (constant tensor factor),
and impose that its index is `f`; this copies `f` from `a,b` to `c`. -/
theorem copy_filter_bound
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0) :
    p.val L U ≤ p.val L T +
      (↑((dist a c + dist b c - dist a b) / 2 * log (Fintype.card I)) : WithBot ℝ) := by
  by_cases hu : U = 0
  · simp [hu]
  have ht : T ≠ 0 := by
    rintro rfl
    exact hu (funext fun x => by simp [hU])
  let w := Flat.width {a, b, c}
  let r := log (Fintype.card I)
  let d := dist a c + dist b c
  rw [p.val_eq_real _ ht, p.val_eq_real _ hu, ← WithBot.coe_add,
      WithBot.coe_le_coe,
      show (dist a c + dist b c - dist a b) / 2 = d - w by
        dsimp only [d, w]
        rw [width_triangle, perim3, dist_comm c a]; ring,
      ← sub_nonpos]
  refine sublinear (A := d * log 3) (B := w * 4 * √r) fun n => ?_
  have at_n {a : Plane} {f : X → I} (hf : L.At a f) :
      (L.pow n).At a (fun x => f ∘ x) :=
    fun _ _ h => funext fun i => hf _ _ (h i)
  have he_n (x) (hx : tpow T n x ≠ 0) : f ∘ x = g ∘ x := by
    simp [tpow, Finset.prod_eq_zero_iff] at hx
    exact funext fun i => he _ (hx i)
  have hU_n (x) : tpow U n x = if f ∘ x = h ∘ x then tpow T n x else 0 := by
    split
    · rename_i eq
      rw [tpow_apply, tpow_apply]
      exact Finset.prod_congr rfl fun i _ =>
        (hU _).trans (ite_eq_left (congrFun eq i))
    · rename_i ne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
      rw [tpow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hU _).trans (ite_eq_right hi))
  have sw := switch_estimate p (at_n hf) (at_n hg) (at_n hh) he_n hU_n
  dsimp only at sw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
      Real.sqrt_mul (Nat.cast_nonneg _),
      p.val_tpow, p.val_tpow, p.val_eq_real _ ht, p.val_eq_real _ hu,
      ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, ← WithBot.coe_add,
      WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at sw
  linarith only [sw]

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.Copy
section

/-!
# Partial bonus by copying

Price lower bound for a incomplete direct sum if we have precisely
a cap step in width geometry. We copy the block label to obtain
a full direct sum, via `copy_filter_bound`. See ABC §§10,12.2.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

private lemma detector {K X I : Type} [Zero K] [Nonempty I] {L : Layout Plane X}
    {t : I → X → K} {s : Finset Plane} (block : IsBlock s L t) {a : Plane} (ha : a ∈ s) :
    ∃ f, L.At a f ∧ ∀ i x, t i x ≠ 0 → f x = i := by
  let ok (x : X) (i : I) := ∃ y, L.rel a x y ∧ t i y ≠ 0
  refine ⟨fun x => Classical.epsilon (ok x), ?_, ?_⟩
  · intro x y h
    refine congrArg _ (funext fun i => propext (exists_congr fun z => and_congr_left
      (fun _ => ⟨fun hx => L.trans (L.symm h) hx, fun hy => L.trans h hy⟩)))
  · intro i x h
    obtain ⟨y, hxy, hy⟩ := Classical.epsilon_spec
      (show ∃ i, ok x i from ⟨i, x, L.refl .., h⟩)
    exact block a ha _ _ _ _ (L.symm hxy) hy h

/-- Partial bonus for a cap step along `a,b`. -/
theorem bonus_insert {s : Finset Plane} {a b c : Plane} (ha : a ∈ s) (hb : b ∈ s)
    (cap : Flat.width (insert c s) = Flat.width s + (dist a c + dist b c - dist a b) / 2) :
    Bonus (insert c s) s := by
  intro K _ v p I X _ _ _ L t z supp block cost
  let M := L.prod (Layout.atom c I)
  -- Word with dummy c-leg. Copying the block label into this leg
  -- gives a genuine direct sum.
  let T : X × I → K := (∑ i, t i) ∘ Prod.fst
  let u := fun i => tmul (t i) (fun j : I => if j = i then (1 : K) else 0)
  obtain ⟨f, hf, hf'⟩ := detector block ha
  obtain ⟨g, hg, hg'⟩ := detector block hb
  have upper : p.val M (∑ i, u i) ≤ p.val L (∑ i, t i) +
      (↑((dist a c + dist b c - dist a b) / 2 * Real.log (Fintype.card I)) : WithBot ℝ) := by
    have hd : p.val M T ≤ p.val L (∑ i, t i) :=
      p.val_pull_le _ (fun _ _ _ r => r.1)
    refine le_trans ?_ (add_le_add hd le_rfl)
    refine copy_filter_bound (f := f ∘ Prod.fst) (g := g ∘ Prod.fst) (h := Prod.snd) p
      (fun _ _ r => hf _ _ r.1) (fun _ _ r => hg _ _ r.1) (fun _ _ r => r.2 rfl) ?_ ?_
    · rintro ⟨x, j⟩ h
      obtain ⟨i, hi⟩ : ∃ i, t i x ≠ 0 := by
        by_contra! hh
        exact h (by simp [T, hh])
      exact (hf' i x hi).trans (hg' i x hi).symm
    · rintro ⟨x, j⟩
      simp only [Finset.sum_apply, u, T, tmul_apply, Function.comp_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      split
      · rename_i he
        subst j
        refine (Finset.sum_eq_single (f x)
          (fun i _ hi => Classical.byContradiction fun h => hi (hf' i x h).symm)
          (by simp)).symm
      · rename_i he
        exact Classical.byContradiction fun h => he (hf' j x h)
  -- Directness in enlarged format gives bonus with full width.
  have suppM : M.supp ⊆ (insert c s : Finset Plane) :=
    (L.supp_prod _).trans (Set.union_subset supp
      ((Layout.supp_atom ..).trans
        (Set.singleton_subset_iff.mpr (Finset.mem_insert_self ..))))
  have direct : IsBlock (insert c s) M u := by
    intro z hz i j x y r hx hy
    simp [u] at hx hy
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
    · exact block _ hz _ _ _ _ r.1 hx.2 hy.2
  have lower :
      (z : WithBot ℝ) + ↑(Flat.width (insert c s) * Real.log (Fintype.card I)) ≤
        p.val M (∑ i, u i) := by
    rw [p.direct (Finset.insert_nonempty ..) suppM direct, ← soft_const]
    apply soft_mono (p.width_nonneg _ (Finset.insert_nonempty ..))
    intro i
    simpa only [M, u, p.val_tmul, p.val_delta, add_zero] using cost i
  rw [cap, add_mul, WithBot.coe_add, ← add_assoc, ← WithBot.coe_add] at lower
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (lower.trans upper)

theorem Scene.bonus (s : Scene) : Bonus s.sites {s.A, s.M, s.T} := by
  have e : s.sites = insert s.L {s.A, s.M, s.T} := Finset.insert_comm ..
  rw [e]
  refine @bonus_insert {s.A, s.M, s.T} s.A s.M s.L (by simp) (by simp) ?_
  rw [← e]
  exact s.width_increment

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.LogCard
section

/-! Log-cardinality formulas, useful for tensor layouts. -/

section

namespace OAI.NumberTheory.ABC.Cost

open Real (log)

lemma log_nat_card_prod (X : Type*) (Y : Type*) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    log (Nat.card (X × Y)) = log (Nat.card X) + log (Nat.card Y) := by
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

lemma log_nat_card_fun (X : Type*) (Y : Type*) [Finite X] :
    log (Nat.card (X → Y)) = Nat.card X * log (Nat.card Y) := by
  rw [Nat.card_fun, Nat.cast_pow, Real.log_pow]

lemma log_card_prod (X : Type*) (Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    log (Fintype.card (X × Y)) = log (Fintype.card X) + log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_prod X Y

lemma log_card_fun (X : Type*) (Y : Type*) [DecidableEq X] [Fintype X] [Fintype Y] :
    log (Fintype.card (X → Y)) = Fintype.card X * log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_fun X Y

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.FinalAssembly
section

/-!
# Assembly of the price argument

Combine the pieces by their interfaces. `ABC.Cost.Main` supplies
the inputs.

A target label satisfying `LooseProbeData.Wins` forces a price jump.
Indeed, for a smaller increment we can apply `MarkedBound`, choose a
residue that permits both decoding and recovery for the matching tensor,
and derive a numerical contradiction from the activation inequality.

Effective abc uses the jump at one target. For classical abc all labels
satisfy the winning conditions, and a pigeonhole estimate gives a label
with a small increment.
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)

private lemma aspect {σ : Scale} {K : Type} [Field K] [NumberField K] {d : Data K σ}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p) :
    log (Nat.card (Fin σ.n → r.V)) ≤
      σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
  rw [log_nat_card_fun, log_nat_card_fun, Nat.card_fin, ← mul_add,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_left r.aspect (by positivity)

/-- Price jump at one target, after a nonempty list of cheap labels
(the cheapness needed here is just the separation condition in `Wins`,
relative to the target's height). We ask for decoding at all labels, as
will hold in the d=2 application. -/
def PriceJump : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K) (_menu : HeightPrice.Menu H) (_recover : Recovery H)
    (i : Fin σ.N) (_ipos : 1 ≤ i.val) (_wins : d.Wins i)
    (_tall : d.Tall (threshold σ)) (_dec : d.Decodable),
    H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar <
      H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1))

set_option maxRecDepth 5000 in
theorem price_jump_of (stack : BoundSpec) (marked : MarkedBound)
    (test : TestSpec) (activate : Activation) :
    PriceJump := by
  intro K _ _ σ d H menu recover i ipos wins tall decodes
  by_contra! low
  have fee := marked d H i tall menu wins low
  obtain ⟨hU, hC⟩ := stack d H decodes
  specialize hU i.val ipos
  specialize hC i

  -- Choose a good residue and test there.
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := test d r R back.mid (le_max_left ..) tailSize i

  -- Apply activation. Its inequality contradicts the numbers.
  refine (Final.mismatch σ hU.upper (aspect r)).not_ge ?_
  refine activate σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

theorem noTransport_of
    (prices : ∀ K : Type, ∀ [Field K] [NumberField K],
      ∃ H : ColdPrice K, HeightPrice.Menu H ∧ Recovery H)
    (stack : BoundSpec) (jump : PriceJump) :
    NoTransport := by
  intro σ
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d wins tall decodes
  obtain ⟨H, menu, recover⟩ := prices K
  obtain ⟨hU, _⟩ := stack d H decodes
  obtain ⟨i, ipos, step⟩ := small_step (σ := σ)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j)) (by
      linear_combination (hU _ σ.N_pos).upper + (hU 1 zero_lt_one).lower)
  refine (jump d H menu recover i ipos (wins i) tall decodes).not_ge (step.trans ?_)
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  gcongr
  exact le_mul_of_one_le_left hm.le (by norm_num)

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.MarkedResult
section

/-!
# Paying for the distinguished position

Proof of the marked tensor bound of §11.3 of the ABC paper. See Spec for
the interface. In the estimates of absolute values we describe bounds
on log sizes as costs (distinct from tensor price). We bound absolute
values at each place directly since the transport entries are integral;
this simplifies the average-smallness bookkeeping relative to
`stack:old` in the paper. The steps:

* Marked tensor with a distinguished **difference**: one layout-local
  restriction gives the requisite upper bound on price.
* Marked tensor with a distinguished **probe**: bound its absolute values.
* The number of entries in marked tensor layouts: choosing the threshold.
* For the distinguished **first probe**, apply the placewise choice
  rule, with decomposition as difference + small probe at each place.
* Use the price increment assumption at the target label.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost
namespace MarkedBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Fintype (card)
open Data

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)

/-- A distinguished probe centered in the first-altertive block.
Specializes to (the image of) C with a = first. -/
def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  (algebraMap (𝓞 K) K) ∘ d.stack (d.spike i (d.probe i a))

/-! ## Cost of differences -/

/--
Marked tensor with a probe *difference* at the distinguished position is no
dearer than the m-fold product at the next step.

Use a single restriction: change just the altertive tag at M, as a
function of the label tag, the altertive tag and whether the position
is distinguished (all available at M). At a nondistinguished position,
keep exactly the earlier labels. At the distinguished position, pick
the required difference into tag (i, first). Zeroing is a pull at
the first altertive, already zero in every stack of differences.
-/
lemma price_difference (i : Fin σ.N) (a : d.Alt)
    (H : ColdPrice K) (m : ℕ) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1))) := by
  let tag (b : Bool) (j : Fin σ.N) (l : d.Alt) : d.Alt :=
    if b then
      if j = i ∧ l = d.first then a else d.first
    else if j.val < i.val then l else d.first
  have old_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag false j l) = d.old i.val j l := by
    simp only [old, tag, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val < i.val
    · rw [ite_eq_left (Nat.lt_succ_of_lt hj), ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, sub_self, ite_self]
  have new_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag true j l) =
        d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l := by
    by_cases h : j = i ∧ l = d.first
    · rcases h with ⟨rfl, rfl⟩
      simp [old, spike, tag]
    · simp [old, spike, tag, h]
  apply markedTensor_price_le (f := fun
    (b, ((α, x, (j, l, y, c), δ), r)) ↦ ((α, x, (j, tag b j l, y, c), δ), r))
  · -- Locality.
    rintro s ⟨b, ⟨_, _, m₁, _⟩, _⟩ ⟨b', ⟨_, _, m₂, _⟩, _⟩
      ⟨hb, ⟨hα, hx, hm, hδ⟩, hr⟩
    refine ⟨⟨hα, hx, fun e => ?_, hδ⟩, hr⟩
    obtain rfl : b = b' := hb e
    obtain rfl : m₁ = m₂ := hm e
    rfl
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [U, U, map_stack_apply, map_stack_apply, old_tag]
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [Pi.sub_apply, distinguished, distinguished, U,
      map_stack_apply, map_stack_apply, map_stack_apply, new_tag]
    split
    · rw [Matrix.sub_apply, map_sub, mul_sub]
    · exact sub_self _

/-! ## Absolute values -/

/-- A difference has the same common upper bound as the probes: at any row the
entry of one or the other is zero (unless the difference is zero). -/
lemma diff_abv (p : LooseProbeData K σ) (i : Fin σ.N) (a : p.Alt)
    (v : Place K) (r : p.Row) (c : p.Col) :
    v.abv ((p.probe i p.first r c : K) - p.probe i a r c) ≤
      exp (Gauge.arch v (3 * p.h i)) := by
  rcases eq_or_ne a p.first with rfl | hne
  · rw [sub_self, map_zero]
    exact (Real.exp_pos _).le
  rcases eq_or_ne (p.probe i p.first r c) 0 with he | he
  · simpa only [he, map_zero, zero_sub, v.abv.map_neg] using p.upper i a v r c
  rw [p.disjoint i a hne r c he c]
  simpa using p.upper i p.first v r c

/-- Integer transport entries cost only at infinity. -/
lemma abv_intCast_le {x : ℤ} {r : ℝ}
    (v : Place K) (hx : |(x : ℝ)| ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    change v x ≤ _
    rwa [v.map_intCast, Int.norm_eq_abs]
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact (Place.isNonarchimedean _ hv).apply_intCast_le_one (by simp) (by simp) (by simp)

/-- At label i, transport costs at most ζ hᵢ / 4, at infinity only. -/
lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_intCast_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp

/-- Multiplying the transport estimate by a block entry estimate;
the mask indicator is harmless. -/
lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv ((algebraMap (𝓞 K) K) (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv (((algebraMap (𝓞 K) K) ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le

lemma distinguished_abv (v : Place K) (i : Fin σ.N) (a : d.Alt) (g : ℝ)
    (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g) :
    ∀ x, v.abv (distinguished d i a x) ≤ exp (g + Gauge.arch v (σ.zeta * d.h i / 4)) := by
  apply stack_abv d
  intro j l r c
  rw [spike]
  split
  · rename_i he
    obtain rfl := he.1
    rw [add_sub_cancel_right]
    exact h r c
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le

lemma U_abv (v : Place K) (n : ℕ) (b : ℝ)
    (budget : ∀ j : Fin σ.N, j.val < n → 4 * d.h j ≤ b) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U n) x) ≤ exp (Gauge.arch v b) := by
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    have : σ.zeta * d.h j ≤ 1 * d.h j :=
      mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
    linarith only [budget j hj, this, d.h_pos j]
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le

/-- Earlier blocks cost little even when repeated m times. -/
lemma old_abv (v : Place K) (i : Fin σ.N) (win : d.Wins i) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U i.val) x) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply U_abv
  intro j hj
  rw [le_div_iff₀ hm0]
  have : 16 * (m : ℝ) ≤ σ.zeta * σ.separation := by
    rw [Scale.separation, mul_add, mul_one, mul_div_cancel₀ _ σ.zeta_pos.ne']
    linarith only [show (m : ℝ) ≤ σ.mstar by exact_mod_cast hm', hm0, σ.zeta_pos]
  linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le,
    mul_le_mul_of_nonneg_left (win.sep j hj) σ.zeta_pos.le]

/-- For a probe costing g at v, total marked tensor cost at v includes also
the transport and (at most) m preceding-stack factors. -/
lemma markedTensor_cost (v : Place K) (i : Fin σ.N) (win : d.Wins i) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar)
    (a : d.Alt) (g : ℝ) (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g)
    (x : Fin m × (Fin m → d.X)) :
    v.abv (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i a) x) ≤
      exp (g + Gauge.arch v (σ.zeta * d.h i / 2)) := by
  refine (markedTensor_abv m ?_ (old_abv d v i win m hm hm')
    (distinguished_abv d v i a g h) x).trans_eq ?_
  · exact Gauge.arch_nonneg v (by have := σ.zeta_pos; have := d.h_pos i; positivity)
  rw [add_assoc, ← Gauge.arch_const_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
    ← Gauge.arch_add]
  congr 3
  ring

/-! ## Layout sizes -/

lemma size_bound (ht : d.Tall (threshold σ)) (i : Fin σ.N)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i := by
  have : NeZero m := ⟨(show 0 < m from hm).ne'⟩
  have hn : (1 : ℝ) ≤ 2 * σ.n := by
    have : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
    linarith
  let R := log (card d.Row) + log (card d.Col) + log (card d.D)
  have hR : 0 ≤ R := add_nonneg
    (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    (Real.log_natCast_nonneg _)
  have hX : log (card d.X) ≤ intercept σ + 2 * σ.n * R := by
    unfold X Base MLeg MinusN PlusN DN
    simp only [log_card_prod, log_card_fun, Fintype.card_fin]
    have hmns := mul_le_mul_of_nonneg_left d.size_minus (Nat.cast_nonneg (α := ℝ) σ.n)
    have hpls := mul_le_mul_of_nonneg_left d.size_plus (Nat.cast_nonneg (α := ℝ) σ.n)
    have halt := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) d.halt
    have hdim := mul_le_mul_of_nonneg_right hn (add_nonneg
      (Real.log_natCast_nonneg (card d.Row)) (Real.log_natCast_nonneg (card d.Col)))
    unfold intercept R
    linear_combination hmns + hpls + halt + hdim
  rw [Nat.card_eq_fintype_card, log_card_prod, log_card_fun, Fintype.card_fin]
  have hint : 0 ≤ intercept σ := by
    have := σ.B_pos
    have := σ.cmask_pos
    have := Real.log_natCast_nonneg σ.N
    have := Real.log_nonneg σ.S_gt_one.le
    unfold intercept
    positivity
  calc
    _ ≤ 16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n * R)) := by
      gcongr
    _ ≤ (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) * (1 + R) := by
      have hac : 0 ≤ 16 + 8 * (log σ.mstar + σ.mstar * intercept σ) := by
        have := Real.log_natCast_nonneg σ.mstar
        positivity
      have hacR := mul_nonneg hac hR
      have hnn : 0 ≤ 8 * (σ.mstar : ℝ) * (2 * σ.n) := by positivity
      linear_combination hacR + hnn
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (ht i) σ.zeta_pos.le
      rw [← mul_assoc, threshold, mul_div_cancel₀ _ σ.zeta_pos.ne'] at h
      simpa only [R, add_assoc] using h

/-! ## Applying the rule -/

lemma price_first (i : Fin σ.N) (win : d.Wins i) (H : ColdPrice K) (ht : d.Tall (threshold σ))
    (menu : HeightPrice.Menu H) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1)) +
        (Flat.width σ.scene.sites + 1) * 300 / σ.zeta) := by
  obtain ⟨f, light, mean, small⟩ := win.saving
  have size := size_bound d ht i m hm hm'
  refine menu (h := d.h i) σ.scene.sites_nonempty
    (wave_supp m d.layout_supp σ.scene.M_mem)
    σ.zeta_pos σ.zeta_le_one ?_ ?_
    (light.add (Gauge.light_arch (σ.zeta * d.h i / 2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) size
  · rw [Gauge.mean_add light (Gauge.light_arch _), Gauge.mean_arch]
    linarith only [mean]
  · intro v x
    refine (markedTensor_cost d v i win m hm hm' _ _ (d.upper i d.first v) x).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_add]
    apply Gauge.arch_mono
    linarith only [d.h_pos i, mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
  · intro v
    obtain ⟨a, ha⟩ := small v
    refine ⟨_, price_difference d i a H m, fun x => ?_⟩
    rw [markedTensor_sub, sub_sub_cancel]
    exact markedTensor_cost d v i win m hm hm' a (f v) ha x

end MarkedBound

open MarkedBound

/-- The price bound for a stack of tensors with a distinguished position. -/
theorem markedBound : MarkedBound := by
  intro σ K _ _ d H i ht menu win low m hm hm'
  refine (price_first d i win H ht menu m hm hm').trans ?_
  rw [WithBot.coe_le_coe, markingCost, ← add_assoc]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, ← mul_div_assoc, mul_one]
  gcongr
  exact (div_le_one (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.cast_le.mpr hm')

open OAI.NumberTheory.Transcendence.Arith NumberField Real

/-- Bounds on the size and absolute values of stack entries through the target
used in the price transfer for effective abc. -/
theorem Data.height_bound {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (ht : d.Tall (threshold σ)) (i : Fin σ.N) (win : d.Wins i) :
    16 + 8 * log (Nat.card d.X) ≤ d.h i ∧
      ∀ (v : Place K) x,
        v.abv ((algebraMap _ K ∘ d.U (i.val + 1)) x) ≤ exp (Gauge.arch v (4 * d.h i)) := by
  constructor
  · have sz := size_bound d ht i 1 le_rfl σ.mstar_pos
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, one_mul, pow_one] at sz
    exact sz.trans (mul_le_of_le_one_left (d.h_pos i).le σ.zeta_le_one)
  · intro v
    apply U_abv
    intro j hj
    have h : j ≤ i := Nat.le_of_lt_succ hj
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (le_mul_of_one_le_left (d.h_pos j).le σ.separation_gt_one.le).trans
        (win.sep j lt)

end OAI.NumberTheory.ABC.Cost

end
end
