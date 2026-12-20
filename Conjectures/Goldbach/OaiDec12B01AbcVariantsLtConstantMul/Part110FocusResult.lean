import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part005LogPrice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part019Defs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part020Restrictions
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part087Descent
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part108Menu

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Cost.MarkedTensor
section

/-!
# Tensor with one distinguished position

The marked tensor construction (`stack:Xm`, §§11.3,12 of the target paper).
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor

variable {S X R R' : Type}

/-- Layout of a marked tensor: the distinguished position is an extra index at site M. -/
def wave (L : Layout S X) (M : S) (m : ℕ) : Layout S (Fin m × (Fin m → X)) :=
  (Layout.atom M _).prod (L.pow m)

/-- Stack of tensor words with one distinguished position. -/
def markedTensor [CommMonoid R] (m : ℕ) (U C : X → R)
    (z : Fin m × (Fin m → X)) : R :=
  ∏ j, (if j = z.1 then C else U) (z.2 j)

lemma wave_supp {L : Layout S X} {M : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) : (wave L M m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hM))
    ((L.supp_pow _).trans hL))

lemma markedTensor_eq_mul_prod_erase [CommMonoid R] (m : ℕ) (U C : X → R)
    (k : Fin m) (x : Fin m → X) :
    markedTensor m U C (k,x) = C (x k) * ∏ j ∈ Finset.univ.erase k, U (x j) := by
  unfold markedTensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [ite_eq_right (Finset.mem_erase.mp hj).1])

lemma markedTensor_map [CommMonoid R] [CommMonoid R'] {F : Type*} [FunLike F R R']
    [MonoidHomClass F R R'] (f : F) (m : ℕ) (U C : X → R) :
    f ∘ markedTensor m U C = markedTensor m (f ∘ U) (f ∘ C) := by
  funext ⟨k,x⟩
  simp only [Function.comp_apply, markedTensor_eq_mul_prod_erase, map_mul, map_prod]

lemma markedTensor_sub [CommRing R] (m : ℕ) (U C C' : X → R) :
    markedTensor m U (C - C') = markedTensor m U C - markedTensor m U C' := by
  funext ⟨k,x⟩
  simp only [Pi.sub_apply, markedTensor_eq_mul_prod_erase, sub_mul]

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.MarkedSpec
section

/-!
# Paying for a distinguished position

This file specifies the price upper bound of Section 11.3 of the ABC
paper (Proposition `stack:coupon`). For effective abc it is
localized to a specified target. Given the characteristic-zero transport
data, the price-with-placewise-choice rule, and a bound on the target's
price increment, its first probe can be inserted as the distinguished
position among many copies of the preceding stack, at fixed price overhead.

As in the paper we use only the characteristic-zero data in this
argument. We do not need the stack prices to be monotone (they are).
We use different constants for the price penalty.

Proof: `ABC.Cost.MarkedResult`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)

/-- Overhead in marked tensor prices (unit from bounded price increment, remainder
from the price-with-placewise-choice rule). -/
def markingCost (σ : Scale) : ℝ :=
  1 + (Flat.width σ.scene.sites + 1) * 300 / σ.zeta

/-- Bound for the dimension-independent contribution to log(stack size). -/
def intercept (σ : Scale) : ℝ :=
  σ.n * σ.B + log σ.N + log σ.S + σ.n * (σ.cmask * σ.B)

/-- Tallness threshold for applying price-with-placewise-choice to marked tensors. -/
def threshold (σ : Scale) : ℝ :=
  (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) / σ.zeta

/-- A single distinguished probe. If adjoining the target would not increase
price by much, we can insert its first probe at controlled cost. -/
def MarkedBound : Prop :=
  ∀ {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (H : ColdPrice K) (i : Fin σ.N),
    d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
    H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1)) ≤
      H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar →
    ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
      H.val (wave d.layout σ.scene.M m)
          (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
        ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ)

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.UpperDefs
section

/-!
# One-sided pricing and residue recovery

Interface for the residue-price comparison (§9). Because only *upper*
bounds are required during the decoder calculation, we carry
Cheap certificates upstairs over the number field instead of a
numerical price downstairs. This means exact operation
rules independent of all sizes! Comparing lifts costs only at two
steps: the rectangle midpoint between two rank estimates, and
recovering the final cold price.

`UpperPrice` is our one-sided price abstraction. It contains rules for
cheapness (products, local operations, sums and wires) with
arbitrary real costs; in particular zero is Cheap to any cost.
`HasMid w n` asserts the approximate joint midpoint convexity rule
for formats of size ≤ n when the second endpoint width is at most w.
`Recovers` ties such an upper price over a residue field to a cold price on
the number field, with one focus tensor fixed in advance.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

structure UpperPrice (F : Type) [Field F] where
  Cheap {X : Type} [Finite X] (L : Layout Plane X) (T : X → F) (b : ℝ) : Prop
  mono' {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b b' : ℝ} :
    Cheap L T b → b ≤ b' → Cheap L T b'
  zero {X : Type} [Finite X] (L : Layout Plane X) (b : ℝ) :
    Cheap L 0 b
  tmul' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b c : ℝ} :
    Cheap L T b → Cheap M U c → Cheap (L.prod M) (tmul T U) (b+c)
  res' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b : ℝ} :
    Cheap L T b → L.Res T M U → Cheap M U b
  sum {X I : Type} [Finite X] [Fintype I] {L : Layout Plane X} {T : I → X → F}
      {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {b : ℝ} :
    (∀ i, Cheap L (T i) b) →
      Cheap L (∑ i, T i) (b + Flat.width s * Real.log (Fintype.card I))
  tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
      {L : ∀ i, Layout Plane (X i)} {T : ∀ i, X i → F} {b : I → ℝ} :
    (∀ i, Cheap (L i) (T i) (b i)) → Cheap (Layout.pi L) (tpi T) (∑ i, b i)
  wire (a b : Plane) (X : Type) [Finite X] :
    Cheap (Layout.wire a b X) (wire X F) (dist a b * Real.log (Nat.card X))

namespace UpperPrice

variable {F : Type} [Field F] (R : UpperPrice F)

def HasMid (w : ℝ) (n : ℕ) : Prop :=
  ∀ {X I : Type} [Finite X] {L : Layout I X} {a b : I → Plane} {T : X → F} {u v : ℝ},
    R.Cheap (L.map a) T u → R.Cheap (L.map b) T v →
    ∀ {s : Finset Plane}, s.Nonempty → (L.map b).supp ⊆ s →
    Flat.width s ≤ w → Nat.card X ≤ n →
    R.Cheap (L.map ((2:ℝ)⁻¹ • a + (2:ℝ)⁻¹ • b)) T
      ((u + v + Flat.width s * Real.log 2)/2)

open NumberField

/-- Upper price compatible with a cold price on all integral tensors (one
direction), recovering in the other direction on the single focus
tensor (with a wire), up to a bounded error. -/
structure Recovers (w : ℝ) (n : ℕ) {K : Type} [Field K] [NumberField K]
    (H : ColdPrice K) (red : 𝓞 K →+* F)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) : Prop where
  mid : R.HasMid w n
  reduce {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → 𝓞 K} {c : ℝ}
    (h : H.val M (algebraMap _ K ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
  recover {Y : Type} [Finite Y] [Nonempty Y] {a b : Plane} {c : ℝ}
    (h : R.Cheap (L.prod (Layout.wire a b Y))
      (tmul (red ∘ T) (OAI.NumberTheory.Transcendence.Tensor.wire Y F)) c)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (ha : a ∈ s) (hb : b ∈ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X * (Nat.card Y)^2 ≤ n) :
    H.val L (algebraMap _ K ∘ T) + (↑(dist a b * Real.log (Nat.card Y)) : WithBot ℝ)
      ≤ ↑(c + Flat.width s * Real.log 2 + 1)

end UpperPrice

open NumberField Filter

/-- Input needed from the residue-price comparison (§9). -/
def Recovery {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
      ∃ R : UpperPrice (ZMod p), R.Recovers w (p^D) H red L T

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.TailSpec
section

/-!
# Price of the stacked tail

Interface for the key saving in Section 12.1, after moving packet legs but
before restoring the other indices (copying masks, sending probe rows and
decoding at T). See also `ABC.Cost.Tail` defining the array.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)

/-- For the plan-view sites A,L,M,T, price of the stack of high-discrepancy
terms before restoring the other indices. `HasMid` is needed for the analysis
with two cuts and thus only the size here appears in the budget hypothesis. -/
def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180)

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.FocusAct
section

/-!
# Activating one factor (ABC, Section 12)

The wire product and decoder operation on the tested factor in
the activation argument, as an abstract linear transformation.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]

/-- Two-site test on one factor.

The input has layout on `X` and an extra row `H` at site T. The
output adds packet indices `B` at A and T. Tensor with a wire
`V` between A and T and apply local kernels. The kernel `f` is
to be local in the A-index; `g` in the T-index (it consumes
the probe row and returns a row). All other indices untouched.

In application `g` incorporates the decoder, postcomposed with
the distinguished probe to keep the row-index format unchanged.
-/
def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.FocusDefs
section

/-!
# Matching tensor

The marked tensor with its position label copied to sites A and T. It
corresponds to the ideal output Y* in Section 12.2 of the ABC paper.
Here the one-factor decoder is postcomposed with the distinguished probe,
so a match ideally reproduces the marked tensor. Also we keep the packet
wire tensor factor separate, so this matching tensor does not depend
on the residue characteristic.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor

variable {S X R : Type}

/-- Marked tensor indices and two more position indices (at A and T). -/
abbrev FocusIdx (m : ℕ) (X : Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m

def focal (L : Layout S X) (M A T : S) (m : ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)

def focus [CommMonoidWithZero R] (m : ℕ) (U C : X → R)
    (y : FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0

lemma focus_map [CommMonoidWithZero R] {R' : Type} [CommMonoidWithZero R']
    {F : Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
    (f : F) (m : ℕ) (U C : X → R) :
    f ∘ focus m U C = focus m (f ∘ U) (f ∘ C) := by
  funext y
  rw [Function.comp_apply, focus, focus]
  split
  · exact congrFun (markedTensor_map ..) _
  · exact map_zero _

lemma FocusIdx.wire_supp {A T : S} {s : Set S} (hA : A ∈ s) (hT : T ∈ s) :
    (Layout.wire A T X).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hA))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)))

lemma focal_supp {L : Layout S X} {M A T : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hA : A ∈ s) (hT : T ∈ s) :
    (focal L M A T m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    (wave_supp _ hL hM) (FocusIdx.wire_supp hA hT))

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.Bonus
section

/-!
# Interface: incomplete direct sum bonus

Used for copying the position label (ABC §10, §12.2).
-/

section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

/-- For tensors supported on sites `s`, directness already at `cs` guarantees
a lower price bound using the width of `cs`. (Weak form: bonus over
a common lower bound on block prices.) -/
def Bonus (s cs : Finset Plane) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {I X : Type} [Fintype I] [Nonempty I] [Finite X]
    {L : Layout Plane X} {t : I → X → K} {b : ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) →
    ((b + Flat.width cs * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i, t i)

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.FocusSpec
section

/-!
# Testing the distinguished position: statement

This is the input/output specification for Section 12.2 of the ABC
paper. No choices of numerical parameters are needed here. Use
`Activation` on a layout with the final leg (the probe row) at T,
an old tensor U and a distinguished tensor C of the same shape.
Both tensors are over the ring of integers, so have a cold price
over the number field and support reduction.

Inputs:
* cold-price lower bound on C, cold price of U, and cold marked tensor
  upper bounds;
* one-sided residue-price rules with recovery on `focus m U C`
  (marked tensor with distinguished label copied to A,T), and size and
  width budgets as in `UpperPrice.Recovers`;
* a test (`HasTest`) on the residue tensors with bounded error cost;
* incomplete direct sum bonus on sites A,M,T.

Conclusion:
An inequality comparing a lower bound for the ideal cost
(position matched) to upper bounds for the actual test and for
the errors, after cancelling the copies of U in m−1 positions.

Proof in `ABC.Cost.FocusResult`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField

/-- There are local kernels for an activation whose errors, compared
to ideal outputs (zero on U; on C, a copy of C with a packet wire),
are cheap. B is the packet index set, V the index set of the wire
used by `act`. Here H is the set of probe row indices. -/
def HasTest {k : Type} [Field k] {X H : Type} [Finite X] [Fintype H]
    (R : UpperPrice k) (A T : Plane) (B V : Type) [Finite B] [Fintype V]
    (L : Layout Plane (X × H)) (U C : X × H → k) (err : ℝ) : Prop :=
  ∃ (f : X × H → B → V → k) (g : X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err

/-- Activation inequality. In `_hMarked`, `fee` is a fixed overhead.
In `_hTest`, `err` is the price upper bound on each of two errors.
For lower bounds the old tensor has price `u` and the distinguished
tensor has price at least `c`. -/
def Activation : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (_hm : 2 ≤ m)
    (_hA : A ∈ s) (_hM : M ∈ s) (_hT : T ∈ s)
    (_hBonus : Bonus s {A, M, T})
    (_hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (_hL : L.supp ⊆ s)
    (_hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (_hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (_hFee : 0 ≤ fee)
    (_hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (_hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (_hw : Flat.width s ≤ widthBudget)
    (_hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (_hTest : HasTest R A T B V L (red ∘ U) (red ∘ C) err),
    c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B) ≤
      fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) +
      2 * Flat.width s * Real.log 2 + 1

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.RestoreSpec
section

/-!
# Price of one test's errors: statement

This is the analogue of Lemma Price of the decoding errors in §12.1 of
“Witt jets, the abc conjecture, and uniform heights on marked curves”.
See `ABC.Cost.RestoreResult` for `testSpec (h : TailSpec) : TestSpec`.

Compared to the manuscript:

* We postcompose the decoder's column output by the distinguished probe so that
  in the ideal match, the tested stack itself is restored verbatim (tensored
  with a packet wire). See `HasTest`.
* The benchmark uses log probe **row** dimension.
* We state exact inequalities for a one-sided price and master-scale parameters.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open NumberField

/-- One test with cheap errors. -/
def TestSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    ∀ i : Fin σ.N,
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U i.val) (r.red ∘ d.C i)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180)

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.UpperBasic
section

/-! # One-sided cheapness rules -/

section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {F X Y : Type} [Field F]
variable {R : UpperPrice F}
variable {L : Layout Plane X} {M : Layout Plane Y}
variable {T T' : X → F} {U : Y → F} {b c : ℝ}

namespace Cheap

section
variable [Finite X] [Finite Y] (h : R.Cheap L T b)
include h

theorem mono (bc : b ≤ c) : R.Cheap L T c :=
  R.mono' h bc

theorem res (hr : L.Res T M U) : R.Cheap M U b :=
  R.res' h hr

theorem tmul (h' : R.Cheap M U c) :
    R.Cheap (L.prod M) (tmul T U) (b+c) :=
  R.tmul' h h'

theorem tpow (n : ℕ) :
    R.Cheap (L.pow n) (tpow T n) (n*b) := by
  simpa using R.tpi (fun (_ : Fin n) => h)

theorem congr {L' : Layout Plane X}
    (hL : L = L') (hT : ∀ x, T x = T' x) (hb : b = c) :
    R.Cheap L' T' c :=
  hL ▸ funext hT ▸ hb ▸ h

theorem neg : R.Cheap L (-T) b := by
  apply h.res
  change L.Res T L (fun x => -T x)
  simpa using Layout.res_mul T (L.pure_const (-1))

theorem pull {f : Y → X} (hf : M.Local L f) :
    R.Cheap M (fun y => T (f y)) b :=
  h.res (Layout.res_pull T hf)

theorem of_pull (f : Y → X) (hf : M.Local L f) (he : ∀ y, U y = T (f y)) :
    R.Cheap M U b :=
  funext he ▸ h.pull hf

theorem of_pull_mul (f : Y → X) (g : Y → F)
    (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_mul T hf hg)

/-- Local substitution with summation over auxiliary variables. -/
theorem of_pull_contract {Z : Type} [Fintype Z] (N : Layout Plane Z)
    (f : Y × Z → X) (g : Y × Z → F)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_contract T hf hg)

variable {s : Finset Plane}

theorem add (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T + T') (max b c + Flat.width s * Real.log 2) := by
  have hi : ∀ i, R.Cheap L (![T,T'] i) (max b c) := by
    intro i
    fin_cases i
    · exact h.mono (le_max_left ..)
    · exact h'.mono (le_max_right ..)
  simpa [Fin.sum_univ_two] using R.sum hs hL hi

theorem sub (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T - T') (max b c + Flat.width s * Real.log 2) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg hs hL

end

theorem of_kernel [Fintype X] [Finite Y] (h : R.Cheap L T b)
    (f : X × Y → F) (hf : (L.prod M).Pure f)
    (he : ∀ y, U y = ∑ x, T x * f (x,y)) :
    R.Cheap M U b :=
  h.res ((L.res_iff M _ _).mpr ⟨f, hf, he⟩)

end Cheap

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Recovers.upper [Finite X] [Finite Y]
    {w n} {K : Type} [Field K] [NumberField K] {H : ColdPrice K} {red : 𝓞 K →+* F}
    {T : X → 𝓞 K} (h : R.Recovers w n H red L T) (M : Layout Plane Y) (U : Y → 𝓞 K) :
    R.Cheap M (red ∘ U) (H.real M (algebraMap _ K ∘ U)) :=
  h.reduce (H.val_le_real ..)

end OAI.NumberTheory.ABC.Cost.UpperPrice

end
end

-- OAI.NumberTheory.ABC.Cost.RestoreRoute
section

/-!
# Restoring masks and probes on a four-site array

Routing restriction for §12.1. Given an array at A, L, M, T, send masks from L to A
and M to T; at M insert a probe and send its row to T; at T apply an arbitrary
decoder depending on that mask.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Restore

open OAI.NumberTheory.Transcendence.Tensor
open Matrix
open scoped Kronecker Classical

/-- Four single-site legs. -/
abbrev quad {S : Type} (A L M T : S) (α X Y δ : Type) : Layout S (α × X × Y × δ) :=
  (Layout.atom A α).prod ((Layout.atom L X).prod ((Layout.atom M Y).prod (.atom T δ)))

/-!
* `X, Y`: transport column, row
* `B, V`: packet input, output indices
* `α, δ`: minus, plus masks
* `I, J`: label, probe tag
* `d, H`: probe column, row
* `m, l`: mask maps
* `U`: source array, e.g., the stacked tails before restoring anything
* `P`: probe (or difference or zero) selected at M
* `D`: decoder including final postcomposition
-/

variable {F : Type} [CommSemiring F]
  {I J X Y α δ B V H d : Type} [Fintype V] [Fintype H]
  (m : X → α) (l : Y → δ)
  (U : B × X × (I × Y) × V → F)
  (P : I → J → Matrix H d F)
  (D : δ → Matrix (B × H) (V × H) F)

/-- Routed array. -/
def route : ((α × X × (I × J × Y × d) × δ) × H) × B × B → F :=
  fun (((a, x, (i, j, y, k), e), r), p, q) =>
    if a = m x ∧ e = l y then
      (D e * ((of fun v p => U (p, x, (i, y), v)) ⊗ₖ P i j)) (q, r) (p, k)
    else 0

variable {S : Type} (A L M T : S)

/-- Routing uses three additional wires. -/
lemma route_res [Finite B] [Finite X] [Finite I] [Finite Y] [Finite α] [Finite δ] :
    ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
      (.wire M T δ)).prod (.wire M T H)).Res
      (tmul (tmul (tmul U (wire α F)) (wire δ F)) (wire H F))
      (((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
        (.wire A T B))
      (route m l U P D) := by
  -- Add contraction indices (v, t) at T and u at M; the row wire identifies t = u.
  let Aux := ((((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
    (.wire A T B)).prod ((Layout.atom T (V × H)).prod (.atom M H)))
  let pull : ((((α × X × (I × J × Y × d) × δ) × H) × B × B) × (V × H) × H) → _ :=
    fun ((((a, x, (i, _, y, _), e), _), p, _), (v, t), u) =>
      ((((p, x, (i, y), v), (a, m x)), (l y, e)), (u, t))
  have hpull : Aux.Local
      ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
        (.wire M T δ)).prod (.wire M T H)) pull := by
    rintro s _ _ ⟨⟨⟨⟨ha, hx, hy, he⟩, _⟩, hp, _⟩, hvt, hu⟩
    exact ⟨⟨⟨⟨hp, hx, fun h => congrArg (fun z => (z.1, z.2.2.1)) (hy h),
        fun h => congrArg (fun z : V × H => z.1) (hvt h)⟩, ha, fun h => congrArg m (hx h)⟩,
      fun h => congrArg (fun z => l z.2.2.1) (hy h), he⟩,
      hu, fun h => congrArg (fun z : V × H => z.2) (hvt h)⟩
  have decode : Aux.At T
      (fun z => D z.1.1.1.2.2.2 (z.1.2.2, z.1.1.2) z.2.1) := by
    rintro _ _ ⟨⟨⟨⟨_, _, _, he⟩, hr⟩, _, hq⟩, hvt, _⟩
    dsimp only
    rw [he rfl, hr rfl, hq rfl, hvt rfl]
  have probe : Aux.At M
      (fun z => let w := z.1.1.1.2.2.1; P w.1 w.2.1 z.2.2 w.2.2.2) := by
    rintro _ _ ⟨⟨⟨⟨_, _, hy, _⟩, _⟩, _⟩, _, hu⟩
    dsimp only
    rw [hy rfl, hu rfl]
  -- Pull source and wires along pull, multiply by decoder and probe entries,
  -- contract (v, t), u. It remains to check the resulting array formula.
  refine Eq.mp (congrArg _ ?_)
    (Layout.res_pull_contract _ hpull (decode.pure.mul probe.pure))
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  rw [Fintype.sum_prod_type]
  simp only [pull, tmul_apply, wire, route]
  by_cases ha : a = m x
  · by_cases he : l y = e
    · rw [ite_eq_left ⟨ha, he.symm⟩, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun vt _ => ?_
      rw [Finset.sum_eq_single_of_mem vt.2 (Finset.mem_univ _)
        (by intro u _ hne; rw [ite_eq_right hne, mul_zero, zero_mul])]
      rw [ite_eq_left ha, ite_eq_left he, ite_eq_left rfl, mul_one, mul_one, mul_one]
      exact mul_left_comm _ _ _
    · simp [he, Ne.symm he]
  · simp [ha]

end OAI.NumberTheory.ABC.Cost.Restore

end
end
end

-- OAI.NumberTheory.ABC.Cost.RestoreTest
section

/-!
# Error of one test as a routed tensor

In §12.1 the test at A feeds the packet input into a wire; at T it applies the
decoder using that wire and the probe row. No label or other information from
M is used.

This file identifies exactly the test error for any stack on which the decoder
is robust: it is the routing (`route`) of the same stacked tail tensor for all
such stacks (`test_error`).
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Restore

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker Classical

variable {F : Type} [Field F] {n : ℕ}
variable {I J X α δ B V H d : Type}

/-- Stack entries: product of transport entries, with their associated masks
copied and a probe selected by the tag. -/
def IsStack (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (P : I → J → Matrix H d F) (U : (((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ))) × H → F) : Prop :=
  ∀ a x i j y k e r, U ((a, x, (i, j, y, k), e), r) =
    if a = m ∘ x ∧ e = l ∘ y then
      (∏ t, R i t (y t) (x t)) * P i j r k
    else 0

lemma IsStack.zero (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F) :
    IsStack m l R (fun _ (_ : J) => (0 : Matrix H d F)) 0 := by
  simp [IsStack]

/-- Test kernel at A. -/
def feed (f : α → Matrix V B F) (z : (((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ))) × H) (p : (Fin n → B)) (v : (Fin n → V)) : F :=
  piKronecker (f ∘ z.1.1) v p

/-- Test kernel at T. -/
def readKernel (D : (((Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F))) (z : (((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ))) × H) (q : (Fin n → B)) (v : (Fin n → V)) (r : H) : F :=
  D z.1.2.2.2 (q, z.2) (v, r)

variable [Fintype V] [Fintype H] [DecidableEq B]
variable {m : X → α} {l : X → δ} {R : I → Fin n → Matrix X X F}
  {P Q : I → J → Matrix H d F}
  {f : α → Matrix V B F} {g : I → Fin n → δ → Matrix V B F}
  {β : ℝ} {π : Matrix B V F}
  {D : (Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F}

/-- The error in testing a stack is exactly a routed tail. -/
lemma test_error {U U' : (((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ))) × H → F} (hU : IsStack m l R P U) (hU' : IsStack m l R Q U')
    (hβ : 0 ≤ β) (hf : ∀ a, π * f a = 1) (hg : ∀ i t c, π * g i t c = 1)
    (hd : ∀ e i j, Robust β (D e) π (fun t => g i t (e t)) (P i j) (Q i j)) :
    act (feed f) (readKernel D) U - tmul U' (wire ((Fin n → B)) F) =
      route (fun x => m ∘ x) (fun y => l ∘ y) (tailTensor β m l R f g) P D := by
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  simp only [Pi.sub_apply, act, feed, readKernel, tmul_apply, route, wire, hU _ _ _ _ _ _ _ _,
    hU' _ _ _ _ _ _ _ _]
  by_cases h : a = m ∘ x ∧ e = l ∘ y
  · simp only [ite_eq_left h]
    let c := ∏ t, R i t (y t) (x t)
    have slice : (of fun v p => tailTensor β m l R f g (p, x, (i, y), v)) =
        c • tail β (f ∘ a) (fun t => g i t (e t)) := by
      rw [h.1, h.2]
      rfl
    rw [slice, smul_kronecker, Matrix.mul_smul, Matrix.smul_apply,
      eq_sub_of_add_eq' (decode_minus (minus := f ∘ a) hβ
        (fun _ => hf _) (fun _ => hg ..) (hd e i j)).symm]
    rw [smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_sub, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => ?_) ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_left_comm c, kroneckerMap_apply, mul_left_comm c]
    · rw [kroneckerMap_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq, ite_eq_left hpq.symm, mul_one, one_mul]
      · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq), mul_zero, zero_mul, mul_zero]
  · simp [ite_eq_right h]

end OAI.NumberTheory.ABC.Cost.Restore

end
end
end

-- OAI.NumberTheory.ABC.Cost.RestoreResult
section

/-!
# One test: restoring and pricing

End of §12.1. See `Restore.test_error` for the tensor identity describing either
test error, `Restore.route_res` for the restriction used to bound its price, and
`TailSpec` for the key input.
-/

namespace OAI.NumberTheory.ABC.Cost

open Restore NumberField OAI.NumberTheory.Transcendence.Tensor

section

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private lemma isStack (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => Transport.red p (d.R i t))
      (fun i j => (z i j).map r.red) (r.red ∘ d.stack z) := by
  intro a x i j y k e h
  rw [d.map_stack_apply]
  split_ifs <;> rfl

/-- General error bound with input probes P decoding to probes Q. -/
private lemma cheap_error (h : TailSpec) (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    {P Q : Fin σ.N → d.Alt → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.X → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => Transport.red p (d.R i t)) P U)
    (hU' : IsStack d.minus d.plus (fun i t => Transport.red p (d.R i t)) Q U')
    (D : d.PlusN → Matrix ((Fin σ.n → r.B) × d.Row) ((Fin σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (P i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire σ.scene.A σ.scene.T (Fin σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin σ.n → r.B) (ZMod p)))
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  have hβ : 0 ≤ σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := h d r R mid hw hn
  have ht1 := R.tmul' ht (R.wire σ.scene.A σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire σ.scene.M σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire σ.scene.M σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, Data.P]
  exact le_of_eq (by abel)

end

/-- Section 12.1: there is a two-site test with cheap errors. -/
theorem testSpec (h : TailSpec) : TestSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn target
  choose D hD using restoring_decoder r.decode target
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩
  -- Locality of the test kernels
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  -- On the old stack the ideal result is zero
  · have z : tmul (0 : d.X → ZMod p) (wire (Fin σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error d r h R mid hw hn (isStack d r (d.old target.val))
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold Data.old
    split
    · rw [Matrix.map_sub (hf := r.red.map_sub)]
      exact (hD e).1 i j
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _
  -- On the singleton stack the ideal result is that same stack with a packet wire
  · have hc := isStack d r (d.spike target (d.probe target d.first))
    refine cheap_error d r h R mid hw hn hc hc D ?_
    intro e i j
    unfold Data.spike
    split
    · next h => rw [h.1]; exact (hD e).2
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.FocusPlay
section

/-!
# Playing a test

Tensor-algebra part of activation (§12.2). We work with n + 1
positions, with n positive. The marked tensor has the distinguished
position as an index at site M. At A and T we have test tags,
obtained as endpoints of a wire, so only tensor entries with
equal test tags can be nonzero.

* We test a factor at the position given by these tags, so
  only the agreement of A and T is needed for carrying out
  this test (not that M knows the test position).
* To compare to the ideal, we then group the errors by test
  position and hit/miss (test of the distinguished factor or
  otherwise). For each group it is *free* to attach those tags
  in the output index type.
-/

namespace OAI.NumberTheory.ABC.Cost.Focus

open OAI.NumberTheory.Transcendence.Tensor

variable {S X B K : Type} {n : ℕ}

/-- Marked tensor indices, A- and T-test tags, and packet indices. -/
abbrev Output (n : ℕ) (X B : Type) :=
  FocusIdx (n + 1) X × B × B

/-- Output layout; the final two indices belong at A and T. -/
abbrev scene (L : Layout S X) (M A T : S) (n : ℕ) (B : Type) :=
  (focal L M A T (n + 1)).prod (Layout.wire A T B)

noncomputable section

variable [CommRing K]

/-! ## Separating a position -/

def word (U C : X → K) (k i : Fin (n + 1)) :=
  if i = k then C else U

def rest (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) : K :=
  ∏ i, word U C k (j.succAbove i) (x (j.succAbove i))

lemma markedTensor_split (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    markedTensor (n + 1) U C (k, x) = word U C k j (x j) * rest U C k j x :=
  Fin.prod_univ_succAbove (fun i => word U C k i (x i)) j

lemma rest_hit (U C : X → K) (j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    rest U C j j x = tpow U n (x ∘ j.succAbove) := by
  simp [rest, word, Fin.succAbove_ne]

/-- Relabel after deleting j. Arbitrary at j. -/
def relabel [NeZero n] (j : Fin (n + 1)) : Fin (n + 1) → Fin n :=
  j.insertNth 0 id

lemma rest_miss [NeZero n] (U C : X → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X) (h : k ≠ j) :
    rest U C k j x = markedTensor n U C (relabel j k, x ∘ j.succAbove) := by
  cases k using j.succAboveCases
  · exact (h rfl).elim
  · simp [rest, word, markedTensor, relabel]

/-! ## Splitting off errors -/

section
variable (U C : X → K) (test : (X → K) → X × B × B → K)

/-- Actual output. k at M is the distinguished tag. a, t are test
tags at A, T. bb are the packet indices. -/
def actual : Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = t then test (word U C k a) (x a, bb) * rest U C k a x else 0

def term (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K) :
    Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = j ∧ t = j ∧ decide (k = j) = hit then
      bad (x j, bb) * rest U C k j x
    else 0

/-- The error grouped for one test position j and one hit/miss bit. -/
def flaw (p : Fin (n + 1) × Bool) : Output n X B → K :=
  term U C p.1 p.2
    (if p.2 then test C - tmul C (wire B K) else test U)

lemma sum_flaw :
    (∑ p : Fin (n + 1) × Bool, flaw U C test p) =
      actual U C test - tmul (focus (n + 1) U C) (wire B K) := by
  funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single (a, decide (k = a))]
  · simp only [flaw, term, Pi.sub_apply, actual, tmul_apply, focus]
    rcases eq_or_ne k a with rfl | h
    · rw [markedTensor_split U C k k]
      by_cases h : t = k
      · simp [word, h]
        rw [sub_mul, mul_right_comm _ (wire B K bb)]
      · simp [h, Ne.symm h]
    · simp [h, Ne.symm h, word, eq_comm]
  · rintro ⟨j, hit⟩ ne
    simp only [flaw, term]
    refine ite_eq_right ?_
    rintro ⟨rfl, _, eq⟩
    exact ne (Prod.ext rfl eq.symm)
end

/-! ## Restrictions of tensors for error groups -/

section
variable (L : Layout S X) (M A T : S)

def mask (j : Fin (n + 1)) (hit : Bool) : Output n X B → K
  | (((k, _), a, t), _) =>
    (if a = j then 1 else 0) *
    (if t = j then 1 else 0) *
    (if decide (k = j) = hit then 1 else 0)

lemma mask_pure (j : Fin (n + 1)) (hit : Bool) :
    (scene L M A T n B).Pure (mask (K := K) j hit) := by
  let layout := scene L M A T n B
  have hA : layout.At A (fun y => if y.1.2.1 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.1 rfl]
  have hT : layout.At T (fun y => if y.1.2.2 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.2 rfl]
  have hM : layout.At M
      (fun y => if decide (y.1.1.1 = j) = hit then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.1.1 rfl]
  exact (hA.pure.mul hT.pure).mul hM.pure

variable [Finite X] [Finite B]
variable (U C : X → K)

/-- If `rest` can be read locally from `r` in the relevant hit/miss
case, the term is a restriction of the factor error times `r`.
All relabelings are for a *fixed* test tag. -/
lemma res_term
    (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K)
    {Z : Type} [Finite Z] {N : Layout S Z} {r : Z → K}
    (readout : Fin (n + 1) × (Fin (n + 1) → X) → Z)
    (hl : (wave L M (n + 1)).Local N readout)
    (hr : ∀ k x, decide (k = j) = hit → rest U C k j x = r (readout (k, x))) :
    ((L.prod (Layout.wire A T B)).prod N).Res (tmul bad r)
      (scene L M A T n B) (term U C j hit bad) := by
  let f : Output n X B → (X × B × B) × Z :=
    fun (((k, x), _, _), bb) => ((x j, bb), readout (k, x))
  have loc : (scene L M A T n B).Local ((L.prod (Layout.wire A T B)).prod N) f :=
    fun s _ _ h => ⟨⟨h.1.1.2 j, h.2⟩, hl s h.1.1⟩
  have eq : term U C j hit bad = fun y => tmul bad r (f y) * mask j hit y := by
    funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
    by_cases h : decide (k = j) = hit
    · by_cases ht : t = j <;> simp [term, f, mask, h, hr k x h, ht]
    · simp [term, mask, h]
  rw [eq]
  exact Layout.res_pull_mul _ loc (mask_pure ..)

variable (test : (X → K) → X × B × B → K)

/-- A hit-group is a restriction of the hit error times n copies of U. -/
lemma res_hit (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (L.pow n)).Res
      (tmul (test C - tmul C (wire B K)) (tpow U n))
      (scene L M A T n B) (flaw U C test (j, true)) := by
  apply res_term L M A T U C j true _ (fun z => z.2 ∘ j.succAbove)
  · exact fun s _ _ h i => h.2 _
  · intro k x e; have := of_decide_eq_true e
    subst k
    exact rest_hit ..

/-- A miss-group is a restriction of the miss error times one shorter
marked tensor. Thus all distinguished positions k ≠ j are handled together. -/
lemma res_miss [NeZero n] (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (wave L M n)).Res
      (tmul (test U) (markedTensor n U C))
      (scene L M A T n B) (flaw U C test (j, false)) := by
  apply res_term L M A T U C j false _
    (fun z => (relabel j z.1, z.2 ∘ j.succAbove))
  · intro s y z h
    exact ⟨fun e => congrArg (relabel j) (h.1 e), fun _ => h.2 _⟩
  · exact fun k x e => rest_miss U C k j x (of_decide_eq_false e)

end

/-! ## Local execution of the actual test -/

section
variable {H V : Type}

/-- Replace the tested position's probe row to read the input entry. -/
def replace (x : Fin (n + 1) → X × H) (t : Fin (n + 1)) (h : H)
    (i : Fin (n + 1)) : X × H :=
  ((x i).1, if i = t then h else (x i).2)

lemma replace_local {D : Layout S X} {T : S}
    {x x' : Fin (n + 1) → X × H} {t t' : Fin (n + 1)} {h h' : H} {s : S}
    (hx : ((D.prod (Layout.atom T H)).pow (n + 1)).rel s x x')
    (ht : s = T → t = t') (hh : s = T → h = h') :
    ((D.prod (Layout.atom T H)).pow (n + 1)).rel s (replace x t h) (replace x' t' h') := by
  intro i
  refine ⟨(hx i).1, fun e => ?_⟩
  simp only [replace, ht e, hh e, (hx i).2 e]

lemma rest_replace (U C : X × H → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X × H) (h : H) :
    rest U C k j (replace x j h) = rest U C k j x := by
  simp [rest, replace, Fin.succAbove_ne]

variable (f : X × H → B → V → K) (g : X × H → B → V → H → K)

/--
Hidden contraction indices: the two ends of the V-wire and the input row.
For pulling from the input, only the *T-side* test tag controls row replacement.
-/
def feed :
    Output n (X × H) B × ((V × V) × H) →
      FocusIdx (n + 1) (X × H) × V × V
  | ((((k, x), a, t), _), (vv, h)) => (((k, replace x t h), a, t), vv)

def factorA : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), a, _), bb), (vv, _)) => f (x a) bb.1 vv.1

def factorT : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), _, t), bb), (vv, h)) => g (x t) bb.2 vv.2 h

variable {L : Layout S (X × H)} {A M T : S}

def jointly (L : Layout S (X × H)) (M A T : S) (n : ℕ) (B V : Type) :=
  (scene L M A T n B).prod ((Layout.wire A T V).prod (Layout.atom T H))

lemma feed_local (D : Layout S X) :
    let L := D.prod (Layout.atom T H)
    (jointly L M A T n B V).Local (scene L M A T n V) feed := by
  intro L s z z' hz
  have hc := hz.1.1.1  -- marked tensor
  have hp := hz.1.1.2  -- position tags
  exact ⟨⟨⟨hc.1, replace_local hc.2 hp.2 hz.2.2⟩, hp⟩, hz.2.1⟩

omit [CommRing K] in
lemma factorA_at (hf : L.At A f) :
    (jointly L M A T n B V).At A (factorA f) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have ef : f (x a) = f (x' a') := by
    have ea : a = a' := hz.1.1.2.1 rfl
    rw [ea]
    exact hf _ _ (hz.1.1.1.2 _)
  simp only [factorA]
  exact congr (congr ef (hz.1.2.1 rfl)) (hz.2.1.1 rfl)

omit [CommRing K] in
lemma factorT_at (hg : L.At T g) :
    (jointly L M A T n B V).At T (factorT g) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have eg : g (x t) = g (x' t') := by
    have et : t = t' := hz.1.1.2.2 rfl
    rw [et]
    exact hg _ _ (hz.1.1.1.2 _)
  simp only [factorT]
  exact congr (congr (congr eg (hz.1.2.2 rfl)) (hz.2.1.2 rfl)) (hz.2.2 rfl)

variable [Fintype V] [Fintype H]

lemma actual_eq (U C : X × H → K) (y : Output n (X × H) B) :
    actual U C (act f g) y =
      ∑ z, tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K) (feed (y, z)) *
        (factorA f (y, z) * factorT g (y, z)) := by
  rcases y with ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  simp only [actual, Fintype.sum_prod_type, tmul_apply, feed, wire, factorA, factorT]
  rcases eq_or_ne a t with rfl | ne
  · simp [act, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_eq_single v]
    · rw [ite_eq_left rfl, markedTensor_split U C k a, rest_replace]
      simp only [replace, ↓reduceIte]
      ac_rfl
    · exact fun _ ne => ite_eq_right (Ne.symm ne)
  · simp [ne]

/-- The actual test is a restriction of the marked tensor times two wires. -/
lemma res_actual [Finite X]
    (shape : ∃ D : Layout S X, L = D.prod (Layout.atom T H))
    (hf : L.At A f) (hg : L.At T g)
    (U C : X × H → K) :
    (scene L M A T n V).Res
      (tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K))
      (scene L M A T n B) (actual U C (act f g)) := by
  obtain ⟨D, rfl⟩ := shape
  rw [funext (actual_eq f g U C)]
  exact Layout.res_pull_contract _ (feed_local D)
    ((factorA_at f hf).pure.mul (factorT_at g hg).pure)

end
end
end OAI.NumberTheory.ABC.Cost.Focus

end

-- OAI.NumberTheory.ABC.Cost.FocusLower
section

/-!
# Lower bound for the ideal output

Separating the packet wire from the matching tensor lets us
handle the entire position bonus in characteristic zero. The
incomplete direct sum bonus applies to the terms of this tensor.
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section
namespace Focus

variable {K X : Type} [Field K] {n : ℕ} {A M T : Plane}
  {L : Layout Plane X}

def block (U C : X → K) (j : Fin n) (y : FocusIdx n X) : K :=
  if y.1.1 = j then focus n U C y else 0

lemma blocks (U C : X → K) :
    focus n U C = ∑ j, block U C j := by
  funext y
  simp [Finset.sum_apply, block]

lemma block_ne {U C : X → K} {j : Fin n} {y : FocusIdx n X}
    (h : block U C j y ≠ 0) :
    y.1.1 = j ∧ y.2.1 = j ∧ y.2.2 = j := by
  rw [block, focus] at h
  split at h
  · rename_i e; subst j
    split at h
    · exact ⟨rfl, by assumption⟩
    · exact (h rfl).elim
  · exact (h rfl).elim

lemma isBlock (U C : X → K) :
    IsBlock {A, M, T} (focal L M A T n) (block U C) := by
  intro a ha i j y z hyz hy hz
  rcases block_ne hy with ⟨my, ay, ty⟩
  rcases block_ne hz with ⟨mz, az, tz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [← ay, ← az]; exact hyz.2.1 rfl
  · rw [← my, ← mz]; exact hyz.1.1 rfl
  · rw [← ty, ← tz]; exact hyz.2.2 rfl

def atTag (j : Fin (n + 1)) (z : (Fin n → X) × X) : FocusIdx (n + 1) X :=
  ((j, j.insertNth z.2 z.1), j, j)

lemma atTag_local (j : Fin (n + 1)) :
    ((L.pow n).prod L).Local (focal L M A T (n + 1)) (atTag j) := by
  intro a z z' h
  refine ⟨⟨fun _ => rfl, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  intro i
  cases i using j.succAboveCases
  · simpa only [atTag, Fin.insertNth_apply_same] using h.2
  · rename_i t
    simpa only [atTag, Fin.insertNth_apply_succAbove] using h.1 t

lemma atTag_get (U C : X → K) (j : Fin (n + 1)) (z : (Fin n → X) × X) :
    tmul (tpow U n) C z = block U C j (atTag j z) := by
  simp only [tmul_apply, block, atTag, focus, ↓reduceIte, and_self, markedTensor]
  rw [Fin.prod_univ_succAbove _ j]
  simp [Fin.succAbove_ne, mul_comm]

end Focus

open Focus

/-- The matching tensor captures the price bonus at the three sites,
before the packet wire is attached. -/
theorem focus_lower
    {K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
    (P : PlanePrice v)
    {A M T : Plane} {s : Finset Plane} (hb : Bonus s {A, M, T})
    (n : ℕ) {L : Layout Plane X} (hs : (focal L M A T (n + 1)).supp ⊆ s)
    {U C : X → K} {u c : ℝ} (hu : P.val L U = ↑u) (hc : (↑c : WithBot ℝ) ≤ P.val L C) :
    ((n * u + c + Flat.width {A, M, T} * Real.log (n + 1) : ℝ) : WithBot ℝ) ≤
      P.val (focal L M A T (n + 1)) (focus (n + 1) U C) := by
  have gain (j : Fin (n + 1)) :
      ((n * u + c : ℝ) : WithBot ℝ) ≤
        P.val (focal L M A T (n + 1)) (block U C j) := by
    apply le_trans _ (P.val_le_of_pull (atTag_local j) (atTag_get U C j))
    rw [P.val_tmul, P.val_tpow, hu, WithBot.coe_add, ← nsmul_eq_mul, WithBot.coe_nsmul]
    exact add_le_add le_rfl hc
  rw [blocks]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hb P hs (isBlock U C) gain

end
end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.FocusResult
section

/-!
# Activation inequality

We compare two evaluations of the ideal output cost.

* Lower: cold price of `focus`, via the incomplete direct sum bonus,
  plus the cost of a packet wire.
* Upper: residue upper price, pricing first the actual output, then
  the costs of correcting its errors.

Recovery connects the two. Importantly the errors are grouped as
in §12.2: the loss for summation uses 2m terms, not m².
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField

namespace Focus

variable {k : Type} [Field k]
variable {R : UpperPrice k} {n : ℕ} {s : Finset Plane} {A M T : Plane} {u fee err : ℝ}

/-- The total error of the test. The old-factor contribution
(including the overhead for the shorter marked tensor at a miss) is
`n * u + fee`, and the remaining terms are the single-test error cost
and a fee for summing `2 * (n + 1)` groups. -/
lemma error [NeZero n]
    {X B : Type} [Finite X] [Finite B]
    {L : Layout Plane X} {U C : X → k}
    {test : (X → k) → X × B × B → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (hu : R.Cheap L U u) (hf : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (ha : R.Cheap (L.prod (Layout.wire A T B)) (test U) err)
    (hb : R.Cheap (L.prod (Layout.wire A T B))
      (test C - tmul C (wire B k)) err) :
    R.Cheap (scene L M A T n B)
      (actual U C test - tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + (err + Flat.width s * (Real.log (n + 1) + Real.log 2))) := by
  have terms (p : Fin (n + 1) × Bool) :
      R.Cheap (scene L M A T n B) (flaw U C test p) ((n * u + fee) + err) := by
    rw [add_comm _ err]
    rcases p with ⟨j, _ | _⟩
    · exact (ha.tmul hn).res (res_miss ..)
    · have power := (hu.tpow n).mono (le_add_of_nonneg_right hf)
      exact (hb.tmul power).res (res_hit ..)
  have allTerms := R.sum hs hsupp terms
  rw [sum_flaw, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by norm_num)] at allTerms
  rwa [← add_assoc]

/-- Upper price for the matching tensor with its wire. -/
lemma upper [NeZero n]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Fintype V]
    {L : Layout Plane (X × H)} {U C : X × H → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (shape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (hu : R.Cheap L U u) (hfee : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (hn' : R.Cheap (wave L M (n + 1)) (markedTensor (n + 1) U C) (((n + 1 : ℕ) : ℝ) * u + fee))
    (htest : HasTest R A T B V L U C err) :
    R.Cheap (scene L M A T n B)
      (tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + max
        (u + dist A T * Real.log (n + 1) + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log (n + 1) + Real.log 2)) +
        Flat.width s * Real.log 2) := by
  obtain ⟨f, g, hf, hg, huErr, hcErr⟩ := htest
  have tags := R.wire A T (Fin (n + 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at tags
  have hactual := ((hn'.tmul tags).tmul (R.wire A T V)).res
    (res_actual f g shape hf hg U C)
  have reorg (x y : ℝ) :
      ((n + 1 : ℕ) : ℝ) * u + fee + x + y = (n * u + fee) + (u + x + y) := by
    push_cast; ring
  rw [reorg] at hactual
  have herror := error hs hsupp hu hfee hn huErr hcErr
  have both := hactual.sub herror hs hsupp
  rwa [sub_sub_cancel, ← add_max] at both

end Focus

/-- Generic activation bound; see `Activation` for the precise hypotheses. -/
theorem activation : Activation := by
  intro K k _ _ _ X H B V _ _ _ _ _ A M T s m L U C P R red u c fee err w d
    hm hA hM hT hbonus hshape hL hU hC hfee hMarked hRec hw hd htest
  obtain (_ | n) := m
  · omega
  have : NeZero n := ⟨by omega⟩
  have hs : s.Nonempty := ⟨_, hA⟩
  have hfocus := focal_supp (n + 1) hL hM hA hT
  have hsupp : (Focus.scene L M A T n B).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hfocus (FocusIdx.wire_supp hA hT))

  -- Reduce both marked tensors; price the ideal over the residue field.
  have coupons (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 1) :
      R.Cheap (wave L M i) (markedTensor i (red ∘ U) (red ∘ C)) (i * u + fee) := by
    rw [← markedTensor_map]
    apply hRec.reduce
    rw [markedTensor_map]
    exact hMarked i hi hi'
  have upper := Focus.upper hs hsupp hshape (hRec.reduce hU.le) hfee
    (coupons n (by omega) (by omega))
    (coupons (n + 1) (by omega) le_rfl) htest
  rw [← focus_map] at upper

  -- Recover and apply the cold lower bound.
  have back := hRec.recover upper hs hfocus hA hT hw hd
  rw [focus_map] at back
  have lower := focus_lower P.toPrice hbonus n hfocus hU hC
  have both := (add_le_add lower le_rfl).trans back
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at both

  rw [Nat.cast_add, Nat.cast_one]
  linear_combination both

end OAI.NumberTheory.ABC.Cost

end
