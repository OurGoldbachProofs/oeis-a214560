import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part019Defs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part030Tensor
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part031Geometry
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part065Convex

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Cost.ProbeRank
section

/-!
# Left inverses

Auxiliary rectangular left-inverse lemmas. Used to derive full probe rank
in characteristic zero directly from a decoder, avoiding a separate rank
hypothesis in Definition `assembly:data`.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open Matrix
open scoped Kronecker

variable {R A K I J U V : Type}

/-- A left inverse modulo a quotient detects full column rank in any
field containing the original ring. -/
lemma leftInverse_detect [CommRing R] [CommRing A] [Nontrivial A] [Field K]
    [Fintype I] [Fintype J] [DecidableEq J]
    {q : R →+* A} (hq : Function.Surjective q)
    {i : R →+* K} (hi : Function.Injective i)
    {S : Matrix I J R} {B : Matrix J I A} (h : B * S.map q = 1) :
    ∃ C : Matrix J I K, C * S.map i = 1 := by
  -- Lift the left inverse arbitrarily.
  obtain ⟨T, hT⟩ : ∃ T : Matrix J I R, T.map q = B :=
    ⟨B.map (fun a => (hq a).choose), Matrix.ext fun _ _ => (hq _).choose_spec⟩
  -- Its product with S has nonzero determinant.
  have hn : (T * S).det ≠ 0 := by
    intro hz
    have hd : ((T * S).map q).det = 0 :=
      (q.map_det _).symm.trans (by rw [hz, map_zero])
    rw [Matrix.map_mul, hT, h, Matrix.det_one] at hd
    exact one_ne_zero hd
  have hu : IsUnit ((T * S).map i).det := by
    rw [show ((T * S).map i).det = _ from (i.map_det _).symm, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff i hi).mpr hn
  refine ⟨((T * S).map i)⁻¹ * T.map i, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu]

/-- A left inverse for a Kronecker product yields one for the right
factor when the left factor has at least one column. -/
lemma leftInverse_of_kronecker [Semiring R] [Fintype U] [Fintype I]
    [DecidableEq V] [DecidableEq J] [Nonempty V]
    {P : Matrix U V R} {S : Matrix I J R} {B : Matrix (V × J) (U × I) R}
    (h : B * (P ⊗ₖ S) = 1) :
    ∃ C : Matrix J I R, C * S = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨Matrix.of (fun j i => ∑ u, B (v,j) (u,i) * P u v), ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e := congrArg (fun M => M (v,j) (v,k)) h
  simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq, true_and, ← mul_assoc] using e

/-- Subtracting off-group rows preserves recoverability. -/
lemma leftInverse_sub [Ring R] [Fintype I] [DecidableEq J]
    {S T : Matrix I J R} (hST : ∀ i, (∀ j, S i j = 0) ∨ (∀ j, T i j = 0))
    {B : Matrix J I R} (h : B * S = 1) :
    ∃ C : Matrix J I R, C * (S - T) = 1 := by
  classical
  refine ⟨Matrix.of (fun j i => if ∀ k, T i k = 0 then B j i else 0), ?_⟩
  rw [← h]
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.of_apply, Matrix.sub_apply]
  split
  · next ht => rw [ht, sub_zero]
  · next ht => rw [zero_mul, ((hST i).resolve_right ht), mul_zero]

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.DataBasic
section

/-!
# Consequences of decodability

We only need one residue characteristic here. Use a test on
packet sections, i.e. no bad channels, at the target. The test
gives the identity on probe columns (tensored with identities on
packet coordinates). Extract a matrix left inverse of the reduced
first probe. Lifting and using disjointness of rows yields left
inverses over the number field for both this probe and its
differences against other probes.
-/

section

namespace OAI.NumberTheory.ABC.Cost.Data

open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

namespace Residue

variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)

/-- Packet dimension also has polynomial growth when the ambient one does. -/
lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _

lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h

end Residue

variable (d : Data K σ)

/-- Full column rank of the first probe. -/
lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB

/-- Full column rank of the probe differences. -/
lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])

end OAI.NumberTheory.ABC.Cost.Data

end
end

-- OAI.NumberTheory.ABC.Cost.StackBoundSpec
section

/-!
# Stack bounds, abstract spec

Section 11 uniform bounds for stacks. Only uses that
* the leg at A is a copy of a mask read off from L;
* one can select a nondegenerate block by restriction at M.

This spec doesn't fix constants or block tag conventions.
The benchmark uses probe **row** dimension (not column as in
manuscript). We only use midpoint convexity rather than the
limiting tangent argument, doubling a lower-bound loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K α D V δ R : Type}

/-- Index shape of a stack in the argument.
α and δ are mask alphabets. D is transport-input.
V (the leg at M) can encode many indices including transport-output,
block tag and probe column. R is probe-row. -/
abbrev Shape (α D V δ R : Type) := (α × D × V × δ) × R

/-- Layout of a stack in the argument, A/L/M/T in manuscript order. -/
abbrev layout (A L M T : Plane) (α D V δ R : Type) :
    Layout Plane (Shape α D V δ R) :=
  ((Layout.atom A α).prod
    ((.atom L D : Layout Plane D).prod
      ((Layout.atom M V).prod (.atom T δ)))).prod (.atom T R)

/-- Wire budget for masked transport: mask to A, transport wire LM, mask to T. -/
def fee (A L M T : Plane) (α D δ : Type) : ℝ :=
  dist A L * Real.log (Nat.card α) +
  dist L M * Real.log (Nat.card D) +
  dist M T * Real.log (Nat.card δ)

/-- Stack price benchmark: fee for masks/transport, plus the cost
of sending the probe row from M to T. -/
def benchmark (A L M T : Plane) (α D δ R : Type) : ℝ :=
  fee A L M T α D δ + dist M T * Real.log (Nat.card R)

/-- Upper bound hypothesis. -/
def Copied [Zero K] (z : Shape α D V δ R → K) (mask : D → α) : Prop :=
  ∀ a x v b i, z ((a, x, v, b), i) ≠ 0 → a = mask x

/-- Constant fibres / uniform mask lengths. -/
def Balanced (mask : D → α) : Prop :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (e : D ≃ α × I), ∀ x, (e x).1 = mask x

variable [Field K]

/-- Full column rank, in the form of existence of a left inverse. -/
def HasLeftInv [Fintype R] (p : Matrix R D K) : Prop :=
  ∃ q : Matrix D R K, q * p = 1

variable {E C : Type}

/-- Lower bound hypothesis: selection of one block.
E is transport-output, C is probe column.
e and p are transport and probe matrices respectively. -/
structure Block [Fintype E] [Fintype R]
    (z : Shape α D V δ R → K) (mask : D → α) (out : E → δ)
    (e : Matrix E D K) (p : Matrix R C K) (idx : E → C → V) : Prop where
  entry : ∀ a x y c b i, z ((a, x, idx y c, b), i) =
    if a = mask x ∧ b = out y then e y x * p i c else 0
  bal_in : Balanced mask
  bal_out : Balanced out
  card_eq : Nat.card D = Nat.card E
  full_transport : HasLeftInv e
  full_probe : HasLeftInv p

/-- Mirror about the AT axis, with LM parallel to AT in our application.
Zero placements L₀, M₀ lie on path AT. -/
structure Mirror (A L M T L' M' L₀ M₀ : Plane) : Prop where
  al : dist A L' = dist A L
  lm : dist L' M' = dist L M
  mt : dist M' T = dist M T
  l_mid : L₀ = (1 / 2 : ℝ) • L + (1 / 2 : ℝ) • L'
  m_mid : M₀ = (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • M'
  path : dist A T = dist A L₀ + dist L₀ M₀ + dist M₀ T

/-- For a stack with one copied mask there is a price upper bound
at the benchmark. If moreover the stack contains a full block,
the price is close to the benchmark, with a lower bound depending on
the fee change from zero placement and log probe aspect ratio. -/
def Spec : Prop :=
  ∀ {K α D V δ R : Type} [Field K]
    [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
    [Finite δ] [Nonempty δ] [Fintype R] [Nonempty R]
    (P : PlanePrice (trivAV K)) (A L M T : Plane)
    (z : Shape α D V δ R → K) (mask : D → α),
    Copied z mask →
    P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) ∧
    ∀ {E C : Type} [Fintype E] [Finite C] [Nonempty C]
      {out : E → δ} {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}
      {L' M' L₀ M₀ : Plane},
      Mirror A L M T L' M' L₀ M₀ → Block z mask out e p idx →
      (↑(benchmark A L M T α D δ R -
        2 * (fee A L M T α D δ - fee A L₀ M₀ T α D δ +
          dist M T * (Real.log (Nat.card R) - Real.log (Nat.card C)))) : WithBot ℝ) ≤
      P.val (layout A L M T α D V δ R) z

end OAI.NumberTheory.ABC.Cost.StackBound

end
end
end

-- OAI.NumberTheory.ABC.Cost.StackBoundProof
section

/-!
# Stack bounds

We use ERH's `val_le_of_pull_contract` for the network operations:
to bound tensor U in terms of tensor T, allow some summed-over variables z
also placed around the plane. Then produce U(y) = ∑ z, T(f(y, z)) * g(y, z)
with local map f (the tuple entries at each site read variables only there)
and g depending only on variables at one site. The price here uses the trivial
absolute value, so we are free to use any field-valued g.

The contraction proofs below follow a pattern: bound by wires via
`val_le_of_pull_contract`; show f local and g pure; then check the
identity by evaluating the sum, often constrained by wire indicators to
a single contributing index.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K α D V δ R C E : Type} [Field K] (P : PlanePrice (trivAV K))
  (A L M T : Plane)

private lemma val_wire_dist (A T : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire A T X) (wire X K) = ↑(dist A T * Real.log (Nat.card X)) := by
  rw [P.val_wire, Flat.Cap.width_pair]

/-- Wire network upper bound. LM supplies x at both ends. L sends mask to A.
M computes tensor entry and sends b and i to T. -/
private lemma upper [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
    [Finite δ] [Nonempty δ] [Finite R] [Nonempty R]
    (z : Shape α D V δ R → K) (mask : D → α) (hc : Copied z mask) :
    P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) := by
  unfold benchmark fee
  rw [WithBot.coe_add, WithBot.coe_add, WithBot.coe_add,
    ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P,
    ← P.val_tmul, ← P.val_tmul, ← P.val_tmul]
  let := Fintype.ofFinite (D × δ × R)
  refine P.val_le_of_pull_contract (.atom M (D × δ × R))
    (fun (((a, x, _, b), i), y, c, j) => ((((a, mask x), (x, y)), (c, b)), (j, i)))
    (fun (((_, _, v, _), _), y, c, j) => z ((mask y, y, v, c), j))
    ?_ (Layout.At.pure (s := M) ?_) (fun _ => trivAV_le_one _) ?_
  -- The dummy (y, c, j) at M specifies the triple (x, b, i)
  -- since wire supports enforce equality. The first wire
  -- enforces that a really is the mask of x.
  · rintro s p q ⟨⟨⟨ha, hx, -, hb⟩, hi⟩, hs⟩
    exact ⟨⟨⟨⟨ha, fun h => congrArg mask (hx h)⟩,
        hx, fun h => congrArg Prod.fst (hs h)⟩,
        (fun h => congrArg (fun a : D × δ × R => a.2.1) (hs h)), hb⟩,
        (fun h => congrArg (fun a : D × δ × R => a.2.2) (hs h)), hi⟩
  · intro p q hpq
    change z ((mask p.2.1, p.2.1, p.1.1.2.2.1, p.2.2.1), p.2.2.2)
      = z ((mask q.2.1, q.2.1, q.1.1.2.2.1, q.2.2.1), q.2.2.2)
    rw [hpq.1.1.2.2.1 rfl, hpq.2 rfl]
  · rintro ⟨⟨a, x, v, b⟩, i⟩
    rw [Finset.sum_eq_single (x, b, i)]
    · by_cases h : a = mask x
      · simp [wire, h]
      · simp [wire, h]
        exact not_not.mp fun hz => h (hc _ _ _ _ _ hz)
    · rintro ⟨y, c, j⟩ - h
      simp only [ne_eq, Prod.mk.injEq, not_and] at h
      by_cases hxy : y = x
      · by_cases hbc : c = b
        · simp [wire, h hxy hbc]
        · simp [wire, hbc]
      · simp [wire, Ne.symm hxy]
    · simp

private abbrev carrierLayout {S : Type} (A L M T : S) (α D E δ : Type) :
    Layout S (α × D × E × δ) :=
  (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))

/-- W_i in the manuscript. -/
private def carrier (mask : D → α) (out : E → δ) (e : Matrix E D K)
    (x : α × D × E × δ) : K :=
  if x.1 = mask x.2.1 ∧ x.2.2.2 = out x.2.2.1 then e x.2.2.1 x.2.1 else 0

/-- Select a block and invert its probe to recover carrier and column wire. -/
private lemma extract [Finite α] [Finite D] [Finite V] [Finite δ]
    [Fintype R] [Fintype E] [Finite C] [Nonempty C]
    {z : Shape α D V δ R → K} {mask : D → α} {out : E → δ}
    {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}
    (h : Block z mask out e p idx) :
    P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist M T * Real.log (Nat.card C)) ≤
    P.val (layout A L M T α D V δ R) z := by
  rw [← val_wire_dist P, ← P.val_tmul]
  obtain ⟨q, hq⟩ := h.full_probe
  refine P.val_le_of_pull_contract (.atom T R)
    (fun (((a, x, y, b), c, _), i) => ((a, x, idx y c, b), i))
    (fun ((_, _, c'), i) => q c' i)
    ?_ (Layout.At.pure (s := T) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s u v ⟨⟨⟨ha, hx, hy, hb⟩, hc, -⟩, hi⟩
    exact ⟨⟨ha, hx, (fun hs => congrArg₂ idx (hy hs) (hc hs)), hb⟩, hi⟩
  · intro u v huv
    exact congrArg₂ q (huv.1.2.2 rfl) (huv.2 rfl)
  · rintro ⟨⟨a, x, y, b⟩, c, c'⟩
    simp only [tmul_apply, carrier, wire, h.entry]
    split
    · rw [eq_comm (a := c), ← Matrix.one_apply, ← hq, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp

/-- Retrieve transport between A, T from carrier and auxiliary wires
sized to the mask fibres. -/
private lemma retrieve [Finite α] [Fintype D] [Fintype E] [Finite δ]
    (mask : D → α) (out : E → δ) (e : Matrix E D K)
    {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (eqi : D ≃ α × I) (eqj : E ≃ δ × J)
    (hi : ∀ x, (eqi x).1 = mask x) (hj : ∀ y, (eqj y).1 = out y) :
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) ≤
      P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist A L * Real.log (Nat.card I)) +
      ↑(dist M T * Real.log (Nat.card J)) := by
  rw [← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  refine P.val_le_of_pull_contract ((Layout.atom L D).prod (.atom M E))
    (fun ((x, y), u, v) =>
     (((mask x, u, v, out y), (eqi x).2, (eqi u).2), (eqj v).2, (eqj y).2))
    (fun _ => 1)
    ?_ (Layout.pure_const ..) (fun _ => trivAV_le_one _) ?_
  -- Outer variables (x, y) live at A, T and compute their masks.
  -- Dummies (u, v) at L, M input to the carrier. On carrier
  -- support these have the claimed masks, and wire support
  -- makes their fibre indices match too, so (u, v) = (x, y).
  · rintro s z z' ⟨⟨hx, hy⟩, hu, hv⟩
    exact ⟨⟨⟨(fun h => congrArg mask (hx h)), hu, hv, (fun h => congrArg out (hy h))⟩,
      (fun h => congrArg (fun u => (eqi u).2) (hx h)),
      (fun h => congrArg (fun u => (eqi u).2) (hu h))⟩,
      (fun h => congrArg (fun v => (eqj v).2) (hv h)),
      (fun h => congrArg (fun v => (eqj v).2) (hy h))⟩
  · rintro ⟨x, y⟩
    rw [Finset.sum_eq_single (x, y)]
    · simp [carrier, wire]
    · rintro ⟨u, v⟩ - h
      simp only [tmul_apply, carrier, wire, ← hi, ← hj, mul_one]
      split
      · rename_i h₀
        split
        · rename_i h₁
          split
          · rename_i h₂
            exact (h (Prod.ext
              (eqi.injective (Prod.ext h₀.1 h₁)).symm
              (eqj.injective (Prod.ext h₀.2.symm h₂)))).elim
          · rw [mul_zero]
        · rw [mul_zero, zero_mul]
      · rw [zero_mul, zero_mul]
    · simp

private lemma val_inj [Finite D] [Nonempty D] [Fintype E]
    {e : Matrix E D K} (he : HasLeftInv e) :
    ↑(dist A T * Real.log (Nat.card D)) ≤
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) := by
  obtain ⟨q, hq⟩ := he
  rw [← val_wire_dist P]
  refine P.val_le_of_pull_contract (.atom T E)
    (fun ((x, _), i) => (x, i))
    (fun ((_, y), i) => q y i)
    (fun _ _ _ h => ⟨h.1.1, h.2⟩)
    (Layout.At.pure (s := T) (fun _ _ h => congrArg₂ q (h.1.2 rfl) (h.2 rfl)))
    (fun _ => trivAV_le_one _) ?_
  rintro ⟨x, y⟩
  simp only [wire]
  rw [eq_comm (a := x), ← Matrix.one_apply, ← hq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- In the flat placement, the lower bound follows by recovery and is
exact: to get a full wire at AT, we add wires precisely sized for
the mask fibres. -/
private lemma flat [Finite α] [Nonempty α] [Finite D] [Nonempty D]
    [Fintype E] [Finite δ] [Nonempty δ]
    (path : dist A T = dist A L + dist L M + dist M T)
    {mask : D → α} {out : E → δ} {e : Matrix E D K}
    (hmask : Balanced mask) (hout : Balanced out)
    (hcard : Nat.card D = Nat.card E) (he : HasLeftInv e) :
    ↑(fee A L M T α D δ) ≤
    P.val (carrierLayout A L M T α D E δ) (carrier mask out e) := by
  obtain ⟨I, _, _, eqi, hi⟩ := hmask
  obtain ⟨J, _, _, eqj, hj⟩ := hout
  let := Fintype.ofFinite D
  have h := (val_inj P A T he).trans
    (retrieve P A L M T mask out e eqi eqj hi hj)
  suffices hlog : fee A L M T α D δ + dist A L * Real.log (Nat.card I) +
      dist M T * Real.log (Nat.card J) = dist A T * Real.log (Nat.card D) by
    rw [← hlog, WithBot.coe_add, WithBot.coe_add] at h
    simpa only [WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)] using h
  unfold fee
  rw [path, add_mul, add_mul]
  have li : Real.log (Nat.card D) = Real.log (Nat.card α) + Real.log (Nat.card I) := by
    rw [Nat.card_congr eqi, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  have lj : Real.log (Nat.card D) = Real.log (Nat.card δ) + Real.log (Nat.card J) := by
    rw [hcard, Nat.card_congr eqj, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  linear_combination -dist A L * li - dist M T * lj

private lemma convex
    [Finite α] [Finite D] [Finite E] [Finite δ]
    {A L M T L' M' L₀ M₀ : Plane} (hm : Mirror A L M T L' M' L₀ M₀)
    (W : α × D × E × δ → K) :
    P.real (carrierLayout A L₀ M₀ T α D E δ) W ≤
    (1 / 2) * P.real (carrierLayout A L M T α D E δ) W +
    (1 / 2) * P.real (carrierLayout A L' M' T α D E δ) W := by
  have h := (P.convexOn_real (carrierLayout (0 : Fin 4) 1 2 3 α D E δ) W).2
    (Set.mem_univ ![A, L, M, T]) (Set.mem_univ ![A, L', M', T])
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hid (x : Plane) : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
    rw [← add_smul]; norm_num
  simpa [-one_div, carrierLayout, Layout.map_prod, Layout.map_atom, hid, hm.l_mid, hm.m_mid]
    using h

/-- Uniform bounds for stacks (abstract form). -/
theorem stackBound : Spec := by
  intro K α D V δ R _ _ _ _ _ _ _ _ _ _ P A L M T z mask hc
  refine ⟨upper P A L M T z mask hc, ?_⟩
  intro E C _ _ _ out e p idx L' M' L₀ M₀ hm hb

  -- Flat placement fee lower bound, in particular carrier nonzero.
  have flat0 := flat P A L₀ M₀ T hm.path hb.bal_in hb.bal_out hb.card_eq hb.full_transport
  have hne : carrier mask out e ≠ 0 := by
    intro h
    rw [h, P.val_zero] at flat0
    exact WithBot.coe_ne_bot (bot_unique flat0)
  rw [P.val_eq_real _ hne, WithBot.coe_le_coe] at flat0

  -- Upper bound at mirror placement. Include probe-column wire.
  have reflUpper := (extract P A L' M' T hb).trans (upper P A L' M' T z mask hc)
  have heq : benchmark A L' M' T α D δ R = benchmark A L M T α D δ R := by
    rw [benchmark, fee, hm.al, hm.lm, hm.mt]; rfl
  rw [P.val_eq_real _ hne, ← WithBot.coe_add, WithBot.coe_le_coe, heq, hm.mt] at reflUpper

  -- Carrier expensive at actual placement by midpoint convexity.
  refine le_trans ?_ (extract P A L M T hb)
  rw [P.val_eq_real _ hne, ← WithBot.coe_add, WithBot.coe_le_coe]
  unfold benchmark at *
  linarith only [flat0, convex P hm (carrier mask out e), reflUpper]

end OAI.NumberTheory.ABC.Cost.StackBound

end
end

-- OAI.NumberTheory.ABC.Cost.StackBoundApply
section

noncomputable section

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace OAI.NumberTheory.ABC.Cost.StackBound

private lemma mirror (s : Scene) :
    Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
  al := s.dist_flip_AL
  lm := by rw [s.flip.dist_LM, s.dist_LM]
  mt := s.dist_flip_MT
  l_mid := s.mid_L.symm
  m_mid := s.mid_M.symm
  path := by
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
    ring

set_option maxRecDepth 5000 in
private lemma loss {S : ℝ} (hS : 10 ^ 10 ≤ S) (hS1 : 1 ≤ S)
    (s : Scene) (hs : s = Scene.ofScale S hS1)
    (α D δ : Type) {l n : ℝ} (hn : 0 ≤ n)
    (ha : Real.log (Nat.card α) ≤ n * S ^ 200)
    (hd : Real.log (Nat.card δ) ≤ n * (S ^ 20 * S ^ 200))
    (hl : l ≤ n) :
    2 * (fee s.A s.L s.M s.T α D δ - fee s.A s.L0 s.M0 s.T α D δ +
      dist s.M s.T * l) ≤ 3 * n * S ^ 120 := by
  have ht : s.t = 1 / S ^ 40 := hs ▸ rfl
  have hg : s.g = S ^ 20 := hs ▸ rfl
  have hscale : s.t ^ 2 * (n * S ^ 200) = n * S ^ 120 := by rw [ht]; field_simp
  have hpos : 0 ≤ n * S ^ 200 := mul_nonneg hn (pow_nonneg (zero_le_one.trans hS1) _)
  have hin : (dist s.A s.L - 1) * Real.log (Nat.card α) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.A s.L - 1) * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_left ha s.al.1
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.al.2 hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hout : (dist s.M s.T - s.g) * Real.log (Nat.card δ) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.M s.T - s.g) * (n * (S ^ 20 * S ^ 200)) :=
        mul_le_mul_of_nonneg_left hd s.mt.1
      _ = (dist s.M s.T - s.g) * s.g * (n * S ^ 200) := by rw [hg]; ring
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.mt' hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hdist : dist s.M s.T ≤ S ^ 120 / 2 := by
    have haux : dist s.M s.T - s.g ≤ 1 := by
      calc
        _ ≤ (dist s.M s.T - s.g) * s.g := le_mul_of_one_le_right s.mt.1 s.gone
        _ ≤ s.t ^ 2 / 2 := s.mt'
        _ ≤ 1 := by nlinarith only [s.th.1, s.th.2]
    rw [hg] at haux
    calc
      _ ≤ S ^ 20 + 1 := sub_le_iff_le_add'.mp haux
      _ ≤ S ^ 21 / 2 := by
        linarith only [one_le_pow₀ (n := 20) hS1,
          mul_le_mul_of_nonneg_right (show 4 ≤ S by linarith only [hS])
            (show 0 ≤ S ^ 20 by positivity)]
      _ ≤ S ^ 120 / 2 := by gcongr; norm_num
  rw [fee, fee, s.dist_AL0, s.dist_LM,
    show dist s.L0 s.M0 = 1 from s.flat.dist_LM, s.dist_M0T]
  linarith only [hin, hout, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ dist s.M s.T from dist_nonneg), mul_le_mul_of_nonneg_right hdist hn]

private lemma balanced_pi {I D A : Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
    {m : D → A} (hm : Transport.EvenFibers m) : Balanced (fun x : I → D => m ∘ x) := by
  obtain ⟨e, he⟩ := hm.exists_prod
  exact ⟨I → Fin (Fintype.card D / Fintype.card A), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

private lemma log_card {n : ℕ} {A : Type} [Fintype A] {b : ℝ}
    (h : Real.log (Fintype.card A) ≤ b) :
    Real.log (Nat.card (Fin n → A)) ≤ n * b := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow]
  gcongr

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (Int.castRingHom K)

private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((Int.castRingHom K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr <| d.det_ne i j

omit [NumberField K] in
private lemma drop_dec {R C : Type} [Fintype R] [DecidableEq C]
    {p : Matrix R C K} (h : ∃ q : Matrix C R K, q * p = 1) :
    HasLeftInv p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq]
  congr
  funext _ _; apply Subsingleton.elim

private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp

private lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

set_option maxRecDepth 5000 in
private lemma bench_eq (d : Data K σ) :
    benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P := by
  simp only [benchmark, fee, Data.P, Nat.card_eq_fintype_card]

set_option maxRecDepth 5000 in
private lemma fee_loss (d : Data K σ) :
    let g A L M T := fee A L M T d.MinusN d.DN d.PlusN
    let s := σ.scene
    2 * (g s.A s.L s.M s.T - g s.A s.L0 s.M0 s.T +
      dist s.M s.T * (Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col))) ≤
      3 * σ.n * σ.S ^ 120 := by
  have hS1 : 1 ≤ σ.S := le_trans (by norm_num) σ.hS
  apply loss σ.hS hS1 σ.scene rfl
  · positivity
  · simpa only [Scale.B_eq] using log_card d.size_minus
  · simpa only [Scale.B_eq, Scale.cmask] using log_card d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  rw [bench_eq d] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d) _) lo, up⟩

end OAI.NumberTheory.ABC.Cost.StackBound

namespace OAI.NumberTheory.ABC.Cost

/-- Uniform bounds for stacks, as specialized to the master scale choices.
Nontrivial U has a full block from label 0; C has one by definition. -/
theorem boundSpec : BoundSpec := by
  intro K _ _ σ d H dec
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply StackBound.inRange d H (d.old j) i l
    rw [Data.old, ite_eq_left (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply StackBound.inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, ite_eq_left ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i

end OAI.NumberTheory.ABC.Cost

end
end
