import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.IsIntegral
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part052BoundCore
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part021Kirsz
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part036MesoSpec
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part051DiskRouting
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part055SeparatorTree
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part057PatchFinish
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part058Crossing
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part072SocketCharge
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part073SeparatorConstruction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part079StackBoundApply
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part082Final
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part083Crossing
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part086Amplification
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part087Descent
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part088SoupCalculus
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part089GrammarStep
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part096PhaseA
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part097PhaseBRows
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part098SeparatorNumeric
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part100Reduction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part102Existence
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part103HostSimulate
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part105Square
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part106Obstruction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part107Transference
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part108Menu
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part109Close
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part111MarkedResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part112TailResult

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
section

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

/-! ### Row statistics -/

private theorem fiber_apply_aux {Row Key : Type} (tag : Row → Key) (m : Multiset Row) (w : Key) :
    Jobs.fiber tag m w = m.filter (tag · = w) := rfl

private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Jobs.total_apply,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]

private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [Jobs.total_apply, Multiset.sum_tab, Finset.mul_sum, Finset.sum_add_distrib]

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)

theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (volume s) (s.B 1) ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
          ⟨0,1,0,1⟩ (by
            exact BoundCore.R_mul s true s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
              (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
              true (s.B recutIndex) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
              (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)))))
          (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)
      + 1),0,1⟩ ⟨1,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩ (by decide +kernel))) (by
        exact BoundCore.R_mul s false s.N (s.B (peak - gap / 10)) ⟨1,0,0,1⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩
          (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
          false (s.B (peak - gap / 10)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.v_B
          s ((10^101 - 1)*((10^200)^4*10^99)))))))

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl

theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [Jobs.total_apply, fiber_apply_aux, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; split_ifs <;> rfl

private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  simp only [roots, Jobs.total_apply, fiber_apply_aux, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl

theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))

/-! ### Validity of an aggregate -/

theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]

private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, Jobs.total_apply, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all

theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.allows, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩

theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]

theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)

/-- Exact public validity at output = profile validity and gate acceptance.
In particular the bounds from compression give size and exponent
bounds, *conditional* on the RHS. -/
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩

theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

/-- Reassembly, exactly. -/
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (((10^200)^3))

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (Nat.clog 2 (Nat.card X) + 3) 3 ⟨0,20000,0,2⟩ ⟨0,0,0,3⟩ (BoundCore.R_add
          s true (Nat.clog 2 (Nat.card X)) 3 ⟨0,20000,0,1⟩ 1 1 (BoundCore.R_trans true (Nat.clog 2 (Nat.card
          X)) (s.B 20000) (BoundCore.v s ⟨0,20000,0,1⟩) hlen (BoundCore.R_of_eq true (s.B 20000) (BoundCore.v
          s ⟨0,20000,0,1⟩) (BoundCore.v_B s 20000))) (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩)
          (BoundCore.v s ⟨0,20000,0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit
          s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,20000,0,1⟩ (by decide +kernel))))) (BoundCore.R_of_eq
          true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,20000,0,6⟩ ⟨0,21000,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B 21000) (BoundCore.v
      s ⟨0,21000,0,1⟩) (BoundCore.v_B s 21000)))))

private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Nat.le_trans (by
        exact BoundCore.L_mul s true (packetLimit s) (2 ^ s.B 10100) ⟨0,10100,0,1⟩ 1 1 (BoundCore.R_trans
          true (packetLimit s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^160))⟩)) (Nat.pow 2 (BoundCore.v
          s ⟨0,10100,0,1⟩)) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160))) (Nat.pow 2 (BoundCore.v
          s ⟨0,0,1,(((10^200)^4*10^160))⟩)) (BoundCore.L_B s (((10^200)^4*10^160)))) (Nat.le_of_lt (BoundCore.two_lt
          (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^4*10^160))⟩ ⟨0,10100,0,1⟩ (by decide +kernel))))) (by
            exact BoundCore.L_pow s true 2 (s.B 10100) ⟨0,0,0,1⟩ ⟨0,10100,0,1⟩ (BoundCore.L_lit_hi s 2
              1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B 10100) (BoundCore.v s ⟨0,10100,0,1⟩)
              (BoundCore.v_B s 10100)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
      s ⟨0,10100,0,2⟩ ⟨0,20000,0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (s.B 20000) ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (BoundCore.L_lit_lo s 2 1
          (by decide +kernel)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s ⟨0,20000,0,1⟩) (BoundCore.v_B
          s 20000)))))

private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))

private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  exact (Nat.le_trans (BoundCore.R_trans true (tiny E.Tile).len (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩)
      (tile_fast E).len_le (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v_B
      s 21000))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,30000,0,1⟩ (by decide +kernel)))
      (BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s ⟨0,30000,0,1⟩) (Nat.le_max_right 4 (w
      s)) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.v_B s 30000)))))

private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (Nat.le_trans (BoundCore.R_add s true (Nat.card E.C.D) 1 ⟨0,1,0,1⟩ 1 1 (BoundCore.R_trans true (Nat.card
      E.C.D) (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) E.C.dim (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s
      ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
      s ⟨0,1,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,1,0,2⟩ ⟨0,2,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B 2) (BoundCore.v s ⟨0,2,0,1⟩)
      (BoundCore.v_B s 2))))

private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (tape s) 2 ⟨0,(10^230),0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true (s.B
          (10 ^ 230)) (BoundCore.v s ⟨0,(10^230),0,1⟩) (BoundCore.v_B s (10^230))) (BoundCore.R_of_eq
          true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(10^230),0,2⟩ ⟨0,(10^240),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 240))
      (BoundCore.v s ⟨0,(10^240),0,1⟩) (BoundCore.v_B s (10^240)))))

private theorem widen : width s ≤ w s := by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B 1000) (BoundCore.v s ⟨0,1000,0,1⟩) (BoundCore.v_B s 1000))
    (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000,0,1⟩ ⟨0,30000,0,1⟩ (by decide +kernel)))
    (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.v_B s 30000))))

private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160))) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^160))⟩))
        (BoundCore.L_B s (((10^200)^4*10^160)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
        s ⟨0,0,1,(((10^200)^4*10^160))⟩ ⟨0,20000,0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B 20000) ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (BoundCore.L_lit_lo s 2
            1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s ⟨0,20000,0,1⟩)
            (BoundCore.v_B s 20000))))))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by exact (Nat.le_trans (BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,2⟩))
        (small_card E) (BoundCore.R_of_eq true (s.B 2) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,2⟩)) (BoundCore.L_B
        s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,2⟩ ⟨0,20000,0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B 20000) ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (BoundCore.L_lit_lo s 2
            1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s ⟨0,20000,0,1⟩)
            (BoundCore.v_B s 20000))))))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Fintype.card (Query s)) (s.B (10 ^ 240)) (Nat.pow 2 (BoundCore.v
        s ⟨0,0,1,(10^240)⟩)) query_card (BoundCore.R_of_eq true (s.B (10 ^ 240)) (Nat.pow 2 (BoundCore.v
        s ⟨0,0,1,(10^240)⟩)) (BoundCore.L_B s (10^240)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt
        (BoundCore.lt_of_dom s ⟨0,0,1,(10^240)⟩ ⟨0,20000,0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B 20000) ⟨0,0,0,1⟩ ⟨0,20000,0,1⟩ (BoundCore.L_lit_lo s 2
            1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s ⟨0,20000,0,1⟩)
            (BoundCore.v_B s 20000))))))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (s.B (10 ^ 210) + (3 * (s.B 21000 + (3 * (fuel s + (fuel
        s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1))
        + 5)) + 5))) 5 ⟨0,(10^210),0,6⟩ 6 1 (by
          exact BoundCore.R_mul s true 3 (s.B (10 ^ 210) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s +
            s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1))
            + 5)) + 5)) ⟨0,0,0,3⟩ ⟨0,(10^210),0,2⟩ (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩)
            (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B (10 ^ 210)) (3 * (s.B 21000 + (3 * (fuel
            s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1))
            + 5) + 1)) + 5)) + 5) ⟨0,(10^210),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v
            s ⟨0,(10^210),0,1⟩) (BoundCore.v_B s (10^210))) (BoundCore.R_trans true (3 * (s.B 21000 +
            (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B
            21000 + 1)) + 5) + 1)) + 5)) + 5) (BoundCore.v s ⟨0,(10^200),0,61⟩) (BoundCore.v s ⟨0,(10^210),0,1⟩)
            (BoundCore.R_add s true (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B
            21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5))) 5 ⟨0,(10^200),0,60⟩
            60 1 (by
              exact BoundCore.R_mul s true 3 (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3
                * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) ⟨0,0,0,3⟩
                ⟨0,(10^200),0,20⟩ (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit
                s 3)) (BoundCore.R_add s true (s.B 21000) (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3
                * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5) ⟨0,(10^200),0,1⟩
                1 19 (BoundCore.R_trans true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v s
                ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v_B
                s 21000)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))
                (BoundCore.R_add s true (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B
                21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1))) 5 ⟨0,(10^200),0,18⟩ 18 1 (by
                  exact BoundCore.R_mul s true 3 (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 +
                    s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) ⟨0,0,0,3⟩ ⟨0,(10^200),0,6⟩
                    (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add
                    s true (fuel s) (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000
                    + s.B 21000 + 1)) + 5) + 1) ⟨0,(10^200),0,1⟩ 1 5 (BoundCore.R_of_eq true (s.B (10
                    ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (BoundCore.R_add
                    s true (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B
                    21000 + 1)) + 5)) 1 ⟨0,(10^200),0,4⟩ 4 1 (BoundCore.R_add s true (fuel s + s.B 21000
                    + 1) (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) ⟨0,(10^200),0,3⟩
                    3 1 (BoundCore.R_add s true (fuel s + s.B 21000) 1 ⟨0,(10^200),0,2⟩ 2 1 (BoundCore.R_add
                    s true (fuel s) (s.B 21000) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10
                    ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (BoundCore.R_trans
                    true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq
                    true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v_B s 21000)) (Nat.le_of_lt
                    (BoundCore.lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
                    true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq
                    true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true (3 *
                    (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) (BoundCore.v s ⟨0,21000,0,19⟩)
                    (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_add s true (3 * (s.B 21000 + s.B 21000
                    + 1 + (s.B 21000 + s.B 21000 + 1))) 5 ⟨0,21000,0,18⟩ 18 1 (by
                      exact BoundCore.R_mul s true 3 (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000
                        + 1)) ⟨0,0,0,3⟩ ⟨0,21000,0,6⟩ (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩)
                        (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B 21000 + s.B 21000 + 1) (s.B
                        21000 + s.B 21000 + 1) ⟨0,21000,0,3⟩ 3 3 (BoundCore.R_add s true (s.B 21000 +
                        s.B 21000) 1 ⟨0,21000,0,2⟩ 2 1 (BoundCore.R_add s true (s.B 21000) (s.B 21000)
                        ⟨0,21000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩)
                        (BoundCore.v_B s 21000)) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩)
                        (BoundCore.v_B s 21000))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                        (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                        (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,21000,0,1⟩
                        (by decide +kernel))))) (BoundCore.R_add s true (s.B 21000 + s.B 21000) 1 ⟨0,21000,0,2⟩
                        2 1 (BoundCore.R_add s true (s.B 21000) (s.B 21000) ⟨0,21000,0,1⟩ 1 1 (BoundCore.R_of_eq
                        true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v_B s 21000)) (BoundCore.R_of_eq
                        true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v_B s 21000))) (BoundCore.R_trans
                        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.R_of_eq
                        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                        s ⟨0,0,0,1⟩ ⟨0,21000,0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 5
                    (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.R_of_eq true 5
                    (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,5⟩ ⟨0,21000,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,21000,0,19⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true
                    1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true
                    1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 5 (BoundCore.v
                s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 5 (BoundCore.v s
                ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩ ⟨0,(10^200),0,1⟩
                (by decide +kernel))))))) (BoundCore.R_trans true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v
            s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s
            5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))))
            (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,61⟩ ⟨0,(10^210),0,1⟩ (by decide +kernel))))))
        (BoundCore.R_trans true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,(10^210),0,1⟩) (BoundCore.R_of_eq
        true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩
        ⟨0,(10^210),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^210),0,7⟩
        ⟨0,(((10^200)^3)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3))) (BoundCore.v
        s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))))))

private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + 0 + 1 + (0 + (0 + 0 + 1) + 1)) 1 ⟨0,(10^200),0,3⟩
          3 1 (BoundCore.R_add s true (fuel s + 0 + 1) (0 + (0 + 0 + 1) + 1) ⟨0,(10^200),0,2⟩ 2 1 (BoundCore.R_add
          s true (fuel s + 0) 1 ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_add s true (fuel s) 0 ⟨0,(10^200),0,1⟩
          1 0 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B
          s (10^200))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^200),0,0⟩)
          (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros
          s ⟨0,0,0,0⟩ ⟨0,(10^200),0,0⟩))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
          s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))
          (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
          true (0 + (0 + 0 + 1) + 1) (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_add
          s true (0 + (0 + 0 + 1)) 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_add s true 0 (0 + 0 + 1) ⟨0,0,0,0⟩ 0 1
          (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_add
          s true (0 + 0) 1 ⟨0,0,0,0⟩ 0 1 (BoundCore.R_add s true 0 0 ⟨0,0,0,0⟩ 0 0 (BoundCore.R_of_eq
          true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v
          s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)))) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1
          (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
          ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,(10^200),0,4⟩ ⟨0,(((10^200)^3)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B
          (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))))))

private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225) + 1 + (0 + 1 + 1
      + A.packetCodec.len * (0 + 2) + 1)) 1 ⟨0,(10^225),0,7⟩ 7 1 (BoundCore.R_add s true (fuel s + s.B
      21000 + 1 + s.B (10 ^ 225) + 1) (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1) ⟨0,(10^225),0,3⟩ 3
      4 (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225)) 1 ⟨0,(10^225),0,2⟩ 2 1 (BoundCore.R_add
      s true (fuel s + s.B 21000 + 1) (s.B (10 ^ 225)) ⟨0,(10^225),0,1⟩ 1 1 (BoundCore.R_trans true (fuel
      s + s.B 21000 + 1) (BoundCore.v s ⟨0,(10^200),0,3⟩) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_add
      s true (fuel s + s.B 21000) 1 ⟨0,(10^200),0,2⟩ 2 1 (BoundCore.R_add s true (fuel s) (s.B 21000)
      ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B
      s (10^200))) (BoundCore.R_trans true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩)
      (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v_B s 21000)) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,21000,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
      s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩
      (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,3⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel))))
      (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225))))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (0 + 1 + 1 + A.packetCodec.len
      * (0 + 2)) 1 ⟨0,(10^225),0,3⟩ 3 1 (BoundCore.R_add s true (0 + 1 + 1) (A.packetCodec.len * (0 +
      2)) ⟨0,(10^225),0,1⟩ 1 2 (BoundCore.R_trans true (0 + 1 + 1) (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
      s ⟨0,(10^225),0,1⟩) (BoundCore.R_add s true (0 + 1) 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_add s true 0 1
      ⟨0,0,0,0⟩ 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v
      s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^225),0,1⟩
      (by decide +kernel)))) (by
        exact BoundCore.R_mul s true A.packetCodec.len (0 + 2) ⟨0,(10^225),0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_trans
          true A.packetCodec.len (s.B (10 ^ 225)) (BoundCore.v s ⟨0,(10^225),0,1⟩) (Starter.packet_fast
          A).len_le (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.v_B
          s (10^225)))) (BoundCore.R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v
          s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
          s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^225),0,1⟩)
      (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
      s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^225),0,8⟩ ⟨0,(((10^200)^3)),0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B
      s (((10^200)^3))))))

private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst

private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd

private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd

private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor

private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f

private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

/-! ### Gate fees -/

private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (1 + amountFuel s + 0) 1 ⟨0,(10^220),0,2⟩ 2 1 (BoundCore.R_add
        s true (1 + amountFuel s) 0 ⟨0,(10^220),0,2⟩ 2 0 (BoundCore.R_add s true 1 (amountFuel s) ⟨0,(10^220),0,1⟩
        1 1 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
        ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v
        s ⟨0,(10^220),0,1⟩) (BoundCore.v_B s (10^220)))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩)
        (BoundCore.v s ⟨0,(10^220),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
        s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^220),0,0⟩))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))))
        (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^220),0,3⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel)))
        (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250))))))

private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (((10^200)^1*10^100))) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (((10^200)^1*10^70)) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (((10^200)^1*10^60)) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact (Nat.le_trans (by
          exact BoundCore.L_mul s true a.natAbs (E.post r A.hot).natAbs ⟨0,(10^250),0,0⟩ 0 2 (BoundCore.R_trans
            true a.natAbs (Nat.pow 2 (BoundCore.v s ⟨0,0,0,0⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^250),0,0⟩))
            (BoundCore.R_trans true a.natAbs 1 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,0⟩)) this (BoundCore.L_lit_hi
            s 1 0 (by decide +kernel))) (BoundCore.R_two true (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s
            ⟨0,(10^250),0,0⟩) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^250),0,0⟩))) (BoundCore.R_trans
            true (E.post r A.hot).natAbs (2 ^ (s.B (10 ^ 250) + s.B (10 ^ 250))) (Nat.pow 2 (BoundCore.v
            s ⟨0,(10^250),0,2⟩)) (Emits.bound_two (post_emits E) r A.hot) (by
              exact BoundCore.L_pow s true 2 (s.B (10 ^ 250) + s.B (10 ^ 250)) ⟨0,0,0,1⟩ ⟨0,(10^250),0,2⟩
                (BoundCore.L_lit_hi s 2 1 (by decide +kernel)) (BoundCore.R_add s true (s.B (10 ^ 250))
                (s.B (10 ^ 250)) ⟨0,(10^250),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v
                s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250))) (BoundCore.R_of_eq true (s.B (10 ^ 250))
                (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250))))))) (Nat.le_trans (Nat.le_of_lt
        (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,(10^250),0,2⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel))))
        (by
          exact BoundCore.L_pow s false 2 (s.B (((10^200)^1*10^60))) ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩
            (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^1*10^60)))
            (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^60)))))))
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (((10^200)^1*10^70)) := by
    refine (Int.natAbs_add_le ..).trans ?_
    exact (Nat.le_trans (BoundCore.R_trans true ((E.fee (E.tile r) d).natAbs + (a * E.post r A.hot).natAbs)
        (Nat.pow 2 ((BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩).add 1)) (Nat.pow 2 (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,2⟩))
        (BoundCore.L_add (E.fee (E.tile r) d).natAbs (a * E.post r A.hot).natAbs (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩)
        (BoundCore.R_trans true (E.fee (E.tile r) d).natAbs (Nat.pow 2 (BoundCore.v s ⟨0,1,0,1⟩)) (Nat.pow
        2 (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩)) (BoundCore.R_trans true (E.fee (E.tile r) d).natAbs
        (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v s ⟨0,1,0,1⟩)) (hf (E.tile r)) (by
          exact BoundCore.L_pow s true 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (BoundCore.L_lit_hi s 2 1 (by decide +kernel))
            (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1)))) (Nat.le_of_lt
        (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1,0,1⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel)))))
        (BoundCore.R_trans true (a * E.post r A.hot).natAbs (2 ^ s.B (((10^200)^1*10^60))) (Nat.pow 2
        (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩)) (hm r) (by
          exact BoundCore.L_pow s true 2 (s.B (((10^200)^1*10^60))) ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩
            (BoundCore.L_lit_hi s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (((10^200)^1*10^60)))
            (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^60))))))) (BoundCore.R_two
        true ((BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩).add 1) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,2⟩)
        (BoundCore.R_add s true (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) 1 ⟨0,(((10^200)^1*10^60)),0,1⟩
        1 1 (Nat.le_refl (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩)) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩
        (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s
        ⟨0,(((10^200)^1*10^60)),0,2⟩ ⟨0,(((10^200)^1*10^70)),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B (((10^200)^1*10^70))) ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^70)),0,1⟩
            (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^1*10^70)))
            (BoundCore.v s ⟨0,(((10^200)^1*10^70)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^70)))))))
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (s.B (((10^200)^1*10^70)) + 2) (1 + (s.B (((10^200)^1*10^60)) + 2)
          * (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0 + 3 * (s.B (((10^200)^1*10^60)) +
          2)) + 2) ⟨0,(((10^200)^1*10^70)),0,2⟩ ⟨0,(2*((10^200)^1*10^60)),0,16⟩ (BoundCore.R_add s true
          (s.B (((10^200)^1*10^70))) 2 ⟨0,(((10^200)^1*10^70)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^1*10^70)))
          (BoundCore.v s ⟨0,(((10^200)^1*10^70)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^70)))) (BoundCore.R_trans
          true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^1*10^70)),0,1⟩) (BoundCore.R_of_eq
          true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,2⟩ ⟨0,(((10^200)^1*10^70)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (1 +
          (s.B (((10^200)^1*10^60)) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0 +
          3 * (s.B (((10^200)^1*10^60)) + 2))) 2 ⟨0,(2*((10^200)^1*10^60)),0,15⟩ 15 1 (BoundCore.R_add
          s true 1 ((s.B (((10^200)^1*10^60)) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^
          250)) 0 + 3 * (s.B (((10^200)^1*10^60)) + 2))) ⟨0,(2*((10^200)^1*10^60)),0,1⟩ 1 14 (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^1*10^60)),0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,(2*((10^200)^1*10^60)),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.R_mul s true (s.B (((10^200)^1*10^60)) + 2) (0 + Emits.evalCost A.publicCodec.len
              (s.B (10 ^ 250)) 0 + 3 * (s.B (((10^200)^1*10^60)) + 2)) ⟨0,(((10^200)^1*10^60)),0,2⟩ ⟨0,(((10^200)^1*10^60)),0,7⟩
              (BoundCore.R_add s true (s.B (((10^200)^1*10^60))) 2 ⟨0,(((10^200)^1*10^60)),0,1⟩ 1 1 (BoundCore.R_of_eq
              true (s.B (((10^200)^1*10^60))) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.v_B
              s (((10^200)^1*10^60)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
              s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
              s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel)))))
              (BoundCore.R_add s true (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0) (3 * (s.B
              (((10^200)^1*10^60)) + 2)) ⟨0,(((10^200)^1*10^60)),0,1⟩ 1 6 (BoundCore.R_trans true (0 +
              Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0) (BoundCore.v s ⟨0,(3*10^250 + 10^210),0,12⟩)
              (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.R_add s true 0 (Emits.evalCost A.publicCodec.len
              (s.B (10 ^ 250)) 0) ⟨0,(3*10^250 + 10^210),0,0⟩ 0 12 (BoundCore.R_trans true 0 (BoundCore.v
              s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(3*10^250 + 10^210),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v
              s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(3*10^250 + 10^210),0,0⟩))
              (by
                exact BoundCore.R_mul s true (s.B (10 ^ 250)) ((s.B (10 ^ 250) + s.B (10 ^ 250) + 2) *
                  (A.publicCodec.len * (0 + s.B (10 ^ 250) + 2) + s.B (10 ^ 250) + 3)) ⟨0,(10^250),0,1⟩
                  ⟨0,(2*10^250 + 10^210),0,12⟩ (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s
                  ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250))) (by
                    exact BoundCore.R_mul s true (s.B (10 ^ 250) + s.B (10 ^ 250) + 2) (A.publicCodec.len
                      * (0 + s.B (10 ^ 250) + 2) + s.B (10 ^ 250) + 3) ⟨0,(10^250),0,3⟩ ⟨0,(10^250 + 10^210),0,4⟩
                      (BoundCore.R_add s true (s.B (10 ^ 250) + s.B (10 ^ 250)) 2 ⟨0,(10^250),0,2⟩ 2 1
                      (BoundCore.R_add s true (s.B (10 ^ 250)) (s.B (10 ^ 250)) ⟨0,(10^250),0,1⟩ 1 1 (BoundCore.R_of_eq
                      true (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250)))
                      (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B
                      s (10^250)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s
                      ⟨0,(10^250),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
                      s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel)))))
                      (BoundCore.R_add s true (A.publicCodec.len * (0 + s.B (10 ^ 250) + 2) + s.B (10
                      ^ 250)) 3 ⟨0,(10^250 + 10^210),0,3⟩ 3 1 (BoundCore.R_add s true (A.publicCodec.len
                      * (0 + s.B (10 ^ 250) + 2)) (s.B (10 ^ 250)) ⟨0,(10^250 + 10^210),0,2⟩ 2 1 (by
                        exact BoundCore.R_mul s true A.publicCodec.len (0 + s.B (10 ^ 250) + 2) ⟨0,(10^210),0,1⟩
                          ⟨0,(10^250),0,2⟩ (BoundCore.R_trans true A.publicCodec.len (s.B (10 ^ 210))
                          (BoundCore.v s ⟨0,(10^210),0,1⟩) (Starter.public_fast A).len_le (BoundCore.R_of_eq
                          true (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩) (BoundCore.v_B s (10^210))))
                          (BoundCore.R_add s true (0 + s.B (10 ^ 250)) 2 ⟨0,(10^250),0,1⟩ 1 1 (BoundCore.R_add
                          s true 0 (s.B (10 ^ 250)) ⟨0,(10^250),0,0⟩ 0 1 (BoundCore.R_trans true 0 (BoundCore.v
                          s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^250),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v
                          s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^250),0,0⟩))
                          (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B
                          s (10^250)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
                          s ⟨0,(10^250),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
                          s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel))))))
                      (BoundCore.R_trans true (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v
                      s ⟨0,(10^250 + 10^210),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v
                      s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250))) (Nat.le_of_lt (BoundCore.lt_of_dom
                      s ⟨0,(10^250),0,1⟩ ⟨0,(10^250 + 10^210),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
                      true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(10^250 + 10^210),0,1⟩) (BoundCore.R_of_eq
                      true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
                      s ⟨0,0,0,3⟩ ⟨0,(10^250 + 10^210),0,1⟩ (by decide +kernel)))))))) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,(3*10^250 + 10^210),0,12⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel)))) (by
                exact BoundCore.R_mul s true 3 (s.B (((10^200)^1*10^60)) + 2) ⟨0,0,0,3⟩ ⟨0,(((10^200)^1*10^60)),0,2⟩
                  (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add
                  s true (s.B (((10^200)^1*10^60))) 2 ⟨0,(((10^200)^1*10^60)),0,1⟩ 1 1 (BoundCore.R_of_eq
                  true (s.B (((10^200)^1*10^60))) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.v_B
                  s (((10^200)^1*10^60)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
                  s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩)
                  (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩
                  (by decide +kernel))))))))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
          s ⟨0,(2*((10^200)^1*10^60)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
          s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(2*((10^200)^1*10^60)),0,1⟩ (by decide +kernel))))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^1*10^70) + 2*((10^200)^1*10^60)),0,32⟩
      ⟨0,(((10^200)^1*10^100)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^1*10^100)))
      (BoundCore.v s ⟨0,(((10^200)^1*10^100)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^100))))))

private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (((10^200)^1*10^100))) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by exact (Nat.le_trans (by
          exact BoundCore.L_pow s true 2 (s.B (((10^200)^1*10^70))) ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^70)),0,1⟩
            (BoundCore.L_lit_hi s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (((10^200)^1*10^70)))
            (BoundCore.v s ⟨0,(((10^200)^1*10^70)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^70))))) (Nat.le_trans
        (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^1*10^70)),0,1⟩ ⟨0,(((10^200)^1*10^100)),0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B (((10^200)^1*10^100))) ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^100)),0,1⟩
            (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^1*10^100)))
            (BoundCore.v s ⟨0,(((10^200)^1*10^100)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^100))))))))
  · rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (BoundCore.v s ⟨0,2,0,1⟩) (small_card
      E) (BoundCore.R_of_eq true (s.B 2) (BoundCore.v s ⟨0,2,0,1⟩) (BoundCore.v_B s 2))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,2,0,1⟩ ⟨0,(((10^200)^1*10^100)),0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B (((10^200)^1*10^100))) (BoundCore.v s ⟨0,(((10^200)^1*10^100)),0,1⟩)
      (BoundCore.v_B s (((10^200)^1*10^100))))))

/-! ### Local checks -/

private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide

private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ (by exact (Nat.le_trans (BoundCore.R_trans true (Fintype.card (Query s)) (s.B (10 ^ 240)) (BoundCore.v s ⟨0,(10^240),0,1⟩)
      query_card (BoundCore.R_of_eq true (s.B (10 ^ 240)) (BoundCore.v s ⟨0,(10^240),0,1⟩) (BoundCore.v_B
      s (10^240)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^240),0,1⟩ ⟨0,(10^250),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩)
      (BoundCore.v_B s (10^250))))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; exact (Nat.le_trans (BoundCore.R_add s true (tiny E.Tile).len 1 ⟨0,21000,0,1⟩ 1 1 (BoundCore.R_trans true
        (tiny E.Tile).len (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (tile_fast E).len_le (BoundCore.R_of_eq
        true (s.B 21000) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.v_B s 21000))) (BoundCore.R_trans true
        1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,21000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,21000,0,1⟩
        (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,21000,0,2⟩ ⟨0,30000,0,1⟩
        (by decide +kernel))) (BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s ⟨0,30000,0,1⟩)
        (Nat.le_max_right 4 (w s)) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩)
        (BoundCore.v_B s 30000)))))
    · rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s
        ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel)))
        (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250)))))
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide

private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all

private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (((10^200)^1*10^60))) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact (Nat.le_trans (BoundCore.R_add s true (4 * (1 + 1)) (s.B (10 ^ 250)) ⟨0,(10^250),0,1⟩ 1 1 (BoundCore.R_trans
      true (4 * (1 + 1)) (BoundCore.v s ⟨0,0,0,8⟩) (BoundCore.v s ⟨0,(10^250),0,1⟩) (by
        exact BoundCore.R_mul s true 4 (1 + 1) ⟨0,0,0,4⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true 4 (BoundCore.v
          s ⟨0,0,0,4⟩) (BoundCore.v_lit s 4)) (BoundCore.R_add s true 1 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,8⟩ ⟨0,(10^250),0,1⟩
      (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩)
      (BoundCore.v_B s (10^250)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^250),0,2⟩
      ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^1*10^60)))
      (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^60))))))

private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (((10^200)^1*10^60))) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all

private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 250)) (s.B (((10^200)^1*10^100)) + (1 + s.B (((10^200)^1*10^60))))
        ⟨0,(((10^200)^1*10^100)),0,1⟩ 1 2 (BoundCore.R_trans true (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩)
        (BoundCore.v s ⟨0,(((10^200)^1*10^100)),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v
        s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^250),0,1⟩
        ⟨0,(((10^200)^1*10^100)),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (s.B (((10^200)^1*10^100)))
        (1 + s.B (((10^200)^1*10^60))) ⟨0,(((10^200)^1*10^100)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B
        (((10^200)^1*10^100))) (BoundCore.v s ⟨0,(((10^200)^1*10^100)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^100))))
        (BoundCore.R_trans true (1 + s.B (((10^200)^1*10^60))) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,2⟩)
        (BoundCore.v s ⟨0,(((10^200)^1*10^100)),0,1⟩) (BoundCore.R_add s true 1 (s.B (((10^200)^1*10^60)))
        ⟨0,(((10^200)^1*10^60)),0,1⟩ 1 1 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
        s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel))))
        (BoundCore.R_of_eq true (s.B (((10^200)^1*10^60))) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩)
        (BoundCore.v_B s (((10^200)^1*10^60))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^1*10^60)),0,2⟩
        ⟨0,(((10^200)^1*10^100)),0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(((10^200)^1*10^100)),0,3⟩ ⟨0,(((10^200)^3)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
        false (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))))))

/-! ### Exterior charges -/

private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card X) (s.B 2) (BoundCore.v s ⟨0,2,0,1⟩) hc (BoundCore.R_of_eq
        true (s.B 2) (BoundCore.v s ⟨0,2,0,1⟩) (BoundCore.v_B s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,2,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v
        s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^ 200) + 0) 1 ⟨0,(10^200),0,2⟩ 2
      1 (BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^ 200)) 0 ⟨0,(10^200),0,2⟩ 2 0 (BoundCore.R_add
      s true (s.L * (0 + 2)) (s.B (10 ^ 200)) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans true (s.L * (0 +
      2)) (BoundCore.v s ⟨0,1000000,0,2⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (by
        exact BoundCore.R_mul s true s.L (0 + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true (s.B
          1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_add s true
          0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))
          (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,1000000,0,2⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 200))
      (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200)))) (BoundCore.R_trans true 0 (BoundCore.v
      s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^200),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩)
      (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^200),0,0⟩))) (BoundCore.R_trans
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
      s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩
      (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,3⟩ ⟨0,(10^220),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩)
      (BoundCore.v_B s (10^220)))))

private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.le_trans (BoundCore.R_trans true A.cap (s.N * s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v
          s ⟨0,1000000,0,2⟩)) A.small.cap (by
            exact BoundCore.L_mul s true s.N (s.B (peak + 10 ^ 20)) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq
              true s.N (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_trans
              true (s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^5) + 10^20)⟩)) (Nat.pow
              2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.R_of_eq true (s.B (peak + 10 ^ 20)) (Nat.pow
              2 (BoundCore.v s ⟨0,0,1,(((10^200)^5) + 10^20)⟩)) (BoundCore.L_B s (((10^200)^5) + 10^20)))
              (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^5) + 10^20)⟩ ⟨0,1000000,0,1⟩
              (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,1000000,0,2⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
              (BoundCore.v_B s (10^200))))))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.le_trans (by
            exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
              2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
              s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,1000000,0,2⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
              (BoundCore.v_B s (10^200))))))
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; exact (Nat.le_trans (by
            exact BoundCore.L_mul s true 3 (s.N * s.B (peak - gap)) ⟨0,1000000,0,1⟩ 1 2 (BoundCore.R_trans
              true 3 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,2⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩))
              (BoundCore.L_lit_hi s 3 2 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))) (by
                exact BoundCore.L_mul s true s.N (s.B (peak - gap)) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq
                  true s.N (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_trans
                  true (s.B (peak - gap)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^100 - 1)*((10^200)^4*10^100))⟩))
                  (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.R_of_eq true (s.B (peak - gap))
                  (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^100 - 1)*((10^200)^4*10^100))⟩)) (BoundCore.L_B
                  s ((10^100 - 1)*((10^200)^4*10^100)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
                  s ⟨0,0,1,((10^100 - 1)*((10^200)^4*10^100))⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))))
          (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,(10^200),0,1⟩
          (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
              (BoundCore.v_B s (10^200))))))
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by exact (Nat.le_trans (by
            exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
              2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
              s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,1000000,0,2⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
              (BoundCore.v_B s (10^200)))))))
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (Nat.le_trans (BoundCore.R_add s true 2 1 ⟨0,0,0,2⟩ 2 1 (BoundCore.R_of_eq true 2 (BoundCore.v s
        ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,2,0,1⟩ (by decide +kernel)))
        (BoundCore.R_of_eq false (s.B 2) (BoundCore.v s ⟨0,2,0,1⟩) (BoundCore.v_B s 2))))
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B (10 ^ 220)) (s.B (10 ^ 220) + 0) ⟨0,(10^220),0,2⟩
        2 1 (BoundCore.R_add s true (fuel s) (s.B (10 ^ 220)) ⟨0,(10^220),0,1⟩ 1 1 (BoundCore.R_trans
        true (fuel s) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq
        true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,(10^200),0,1⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
        true (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.v_B s (10^220)))) (BoundCore.R_add
        s true (s.B (10 ^ 220)) 0 ⟨0,(10^220),0,1⟩ 1 0 (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v
        s ⟨0,(10^220),0,1⟩) (BoundCore.v_B s (10^220))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩)
        (BoundCore.v s ⟨0,(10^220),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
        s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^220),0,0⟩)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(10^220),0,3⟩ ⟨0,(((10^200)^3)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B
        (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))))))

set_option maxRecDepth 5000 in
theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B
        s (10^200))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,1⟩ ⟨0,(((10^200)^3)),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200)) (BoundCore.v
        s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))))))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by exact (Nat.le_trans (by
          exact BoundCore.L_pow s true 2 (s.B (((10^200)^1*10^70))) ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^70)),0,1⟩
            (BoundCore.L_lit_hi s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (((10^200)^1*10^70)))
            (BoundCore.v s ⟨0,(((10^200)^1*10^70)),0,1⟩) (BoundCore.v_B s (((10^200)^1*10^70))))) (Nat.le_trans
        (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^1*10^70)),0,1⟩ ⟨0,(((10^200)^3)),0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200)) ⟨0,0,0,1⟩ ⟨0,(((10^200)^3)),0,1⟩
            (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 200 * 10
            ^ 200 * 10 ^ 200)) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3))))))))
    exp_easy := he.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^1*10^100))) (BoundCore.v s ⟨0,(((10^200)^1*10^100)),0,1⟩)
        (BoundCore.v_B s (((10^200)^1*10^100)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^1*10^100)),0,1⟩
        ⟨0,(((10^200)^3)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200 * 10 ^ 200
        * 10 ^ 200)) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))))))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩

end Stage

/-- Second cut completed. -/
theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
section

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

namespace Separator.Fast
variable [Numeric]

theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _

    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel

variable (s : Scale)

abbrev base := (10:ℕ)^24

def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (Nat.le_trans (BoundCore.R_of_eq true 4096 (BoundCore.v s ⟨0,0,0,4096⟩) (BoundCore.v_lit s 4096))
        (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,4096⟩ ⟨0,(10^24),0,1⟩ (by decide +kernel)))
        (BoundCore.R_of_eq false (s.B base) (BoundCore.v s ⟨0,(10^24),0,1⟩) (BoundCore.v_B s (10^24)))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]

abbrev Q := s.B (((10^200)^4*10^102))
abbrev depth := (((10^200)^4*10^105)) * s.T

set_option maxRecDepth 5000 in
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact (Nat.le_trans (by
        exact BoundCore.R_mul s true 2 s.mesoShrink ⟨0,0,0,2⟩ ⟨0,(2*((10^200)^4*10^100)),0,1⟩ (BoundCore.R_of_eq
          true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true (s.B (2 * gap))
          (BoundCore.v s ⟨0,(2*((10^200)^4*10^100)),0,1⟩) (BoundCore.v_B s (2*((10^200)^4*10^100)))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(2*((10^200)^4*10^100)),0,2⟩ ⟨0,(((10^200)^4*10^102)),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^4*10^102))) (BoundCore.v s ⟨0,(((10^200)^4*10^102)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^102))))))
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact (Nat.le_trans (by
        exact BoundCore.L_mul s true 4 (Q s) ⟨0,0,1,1⟩ 1 (((10^200)^4*10^102)) (BoundCore.R_trans true
          4 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,2⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,1⟩)) (BoundCore.L_lit_hi
          s 4 2 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩
          ⟨0,0,1,1⟩ (by decide +kernel))))) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^102))) (Nat.pow
          2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102))⟩)) (BoundCore.L_B s (((10^200)^4*10^102))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^4*10^102) + 1)⟩ ⟨0,0,1,(((10^200)^4*10^105))⟩
      (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (depth s) ⟨0,0,0,1⟩ ⟨0,0,1,(((10^200)^4*10^105))⟩ (BoundCore.L_lit_lo
          s 2 1 (by decide +kernel)) (by
            exact BoundCore.R_mul s false (((10^200)^4*10^105)) s.T ⟨0,0,0,(((10^200)^4*10^105))⟩ ⟨0,0,1,1⟩
              (by
                exact BoundCore.R_pow s false 10 905 ⟨0,0,0,10⟩ (BoundCore.R_of_eq false 10 (BoundCore.v
                  s ⟨0,0,0,10⟩) (BoundCore.v_lit s 10))) (BoundCore.R_of_eq false s.T (BoundCore.v s ⟨0,0,1,1⟩)
              (BoundCore.v_T s))))))
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by exact (Nat.le_trans (by
        exact BoundCore.L_mul s true (1025 ^ (4096 * depth s)) (Q s * 4 + 1) ⟨0,0,1,(45056*((10^200)^4*10^105))⟩
          (45056*((10^200)^4*10^105)) (((10^200)^4*10^102) + 2) (by
            exact BoundCore.L_pow s true 1025 (4096 * depth s) ⟨0,0,0,11⟩ ⟨0,0,1,(4096*((10^200)^4*10^105))⟩
              (BoundCore.L_lit_hi s 1025 11 (by decide +kernel)) (by
                exact BoundCore.R_mul s true 4096 (depth s) ⟨0,0,0,4096⟩ ⟨0,0,1,(((10^200)^4*10^105))⟩
                  (BoundCore.R_of_eq true 4096 (BoundCore.v s ⟨0,0,0,4096⟩) (BoundCore.v_lit s 4096))
                  (by
                    exact BoundCore.R_mul s true (((10^200)^4*10^105)) s.T ⟨0,0,0,(((10^200)^4*10^105))⟩
                      ⟨0,0,1,1⟩ (by
                        exact BoundCore.R_pow s true 10 905 ⟨0,0,0,10⟩ (BoundCore.R_of_eq true 10 (BoundCore.v
                          s ⟨0,0,0,10⟩) (BoundCore.v_lit s 10))) (BoundCore.R_of_eq true s.T (BoundCore.v
                      s ⟨0,0,1,1⟩) (BoundCore.v_T s))))) (BoundCore.R_trans true (Q s * 4 + 1) (Nat.pow
          2 ((BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102) + 1)⟩).add 1)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102)
          + 2)⟩)) (BoundCore.L_add (Q s * 4) 1 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102) + 1)⟩) (by
            exact BoundCore.L_mul s true (Q s) 4 ⟨0,0,1,(((10^200)^4*10^102))⟩ (((10^200)^4*10^102)) 1
              (BoundCore.R_of_eq true (s.B (((10^200)^4*10^102))) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102))⟩))
              (BoundCore.L_B s (((10^200)^4*10^102)))) (BoundCore.R_trans true 4 (Nat.pow 2 (BoundCore.v
              s ⟨0,0,0,2⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,1⟩)) (BoundCore.L_lit_hi s 4 2 (by decide +kernel))
              (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,0,1,1⟩ (by decide +kernel))))))
          (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,0⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102)
          + 1)⟩)) (BoundCore.L_lit_hi s 1 0 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,0⟩ ⟨0,0,1,(((10^200)^4*10^102) + 1)⟩ (by decide +kernel)))))) (BoundCore.R_two true
          ((BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102) + 1)⟩).add 1) (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102)
          + 2)⟩) (BoundCore.R_add s true (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102) + 1)⟩) 1 ⟨0,0,1,(((10^200)^4*10^102)
          + 1)⟩ (((10^200)^4*10^102) + 1) 1 (Nat.le_refl (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102) +
          1)⟩)) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ (by decide +kernel)))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt
      (BoundCore.lt_of_dom s ⟨0,0,1,(45056001*((10^200)^4*10^102) + 2)⟩ ⟨0,0,1,(((10^200)^4*10^150))⟩
      (by decide +kernel)))) (BoundCore.R_of_eq false (s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200
      * 10 ^ 150)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩)) (BoundCore.L_B s (((10^200)^4*10^150))))))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (base * 32 ^ 34)) (BoundCore.v s ⟨0,(1496577676626844588240573268701473812127674924007424*10^24),0,1⟩)
        (BoundCore.v_B s (1496577676626844588240573268701473812127674924007424*10^24))) (Nat.le_trans
        (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(1496577676626844588240573268701473812127674924007424*10^24),0,1⟩
        ⟨0,(10^100),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 100)) (BoundCore.v
        s ⟨0,(10^100),0,1⟩) (BoundCore.v_B s (10^100)))))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.R_trans true (4 * s.mesoNames + 1) (Nat.pow 2 ((BoundCore.v s ⟨0,(10^20),0,2⟩).add
      1)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^20),0,3⟩)) (BoundCore.L_add (4 * s.mesoNames) 1 (BoundCore.v
      s ⟨0,(10^20),0,2⟩) (by
        exact BoundCore.L_mul s true 4 s.mesoNames ⟨0,(10^20),0,1⟩ 1 1 (BoundCore.R_trans true 4 (Nat.pow
          2 (BoundCore.v s ⟨0,0,0,2⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^20),0,1⟩)) (BoundCore.L_lit_hi
          s 4 2 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩
          ⟨0,(10^20),0,1⟩ (by decide +kernel))))) (by
            exact BoundCore.L_pow s true 2 (s.B (10 ^ 20)) ⟨0,0,0,1⟩ ⟨0,(10^20),0,1⟩ (BoundCore.L_lit_hi
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩)
              (BoundCore.v_B s (10^20))))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,0⟩))
      (Nat.pow 2 (BoundCore.v s ⟨0,(10^20),0,2⟩)) (BoundCore.L_lit_hi s 1 0 (by decide +kernel)) (Nat.le_of_lt
      (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,0⟩ ⟨0,(10^20),0,2⟩ (by decide +kernel)))))) (BoundCore.R_two
      true ((BoundCore.v s ⟨0,(10^20),0,2⟩).add 1) (BoundCore.v s ⟨0,(10^20),0,3⟩) (BoundCore.R_add s
      true (BoundCore.v s ⟨0,(10^20),0,2⟩) 1 ⟨0,(10^20),0,2⟩ 2 1 (Nat.le_refl (BoundCore.v s ⟨0,(10^20),0,2⟩))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(10^20),0,1⟩ (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
      s ⟨0,(10^20),0,3⟩ ⟨0,(10^24),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (s.B base) ⟨0,0,0,1⟩ ⟨0,(10^24),0,1⟩ (BoundCore.L_lit_lo s 2 1
          (by decide +kernel)) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s ⟨0,(10^24),0,1⟩) (BoundCore.v_B
          s (10^24))))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (by
        exact BoundCore.L_mul s true 1024 (Q s) ⟨0,0,1,1⟩ 1 (((10^200)^4*10^102)) (BoundCore.R_trans true
          1024 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,10⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,1⟩)) (BoundCore.L_lit_hi
          s 1024 10 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,10⟩
          ⟨0,0,1,1⟩ (by decide +kernel))))) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^102))) (Nat.pow
          2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^102))⟩)) (BoundCore.L_B s (((10^200)^4*10^102))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^4*10^102) + 1)⟩ ⟨0,(10^24),0,1⟩
      (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (s.B base) ⟨0,0,0,1⟩ ⟨0,(10^24),0,1⟩ (BoundCore.L_lit_lo s 2 1
          (by decide +kernel)) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s ⟨0,(10^24),0,1⟩) (BoundCore.v_B
          s (10^24))))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.R_add s true (4096 * depth s) 1 ⟨0,0,1,(4096*((10^200)^4*10^105))⟩ (4096*((10^200)^4*10^105))
      1 (by
        exact BoundCore.R_mul s true 4096 (depth s) ⟨0,0,0,4096⟩ ⟨0,0,1,(((10^200)^4*10^105))⟩ (BoundCore.R_of_eq
          true 4096 (BoundCore.v s ⟨0,0,0,4096⟩) (BoundCore.v_lit s 4096)) (by
            exact BoundCore.R_mul s true (((10^200)^4*10^105)) s.T ⟨0,0,0,(((10^200)^4*10^105))⟩ ⟨0,0,1,1⟩
              (by
                exact BoundCore.R_pow s true 10 905 ⟨0,0,0,10⟩ (BoundCore.R_of_eq true 10 (BoundCore.v
                  s ⟨0,0,0,10⟩) (BoundCore.v_lit s 10))) (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩)
              (BoundCore.v_T s)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s
      ⟨0,0,1,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,1,(4096*((10^200)^4*10^105) + 1)⟩ ⟨0,(10^24),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B base) (BoundCore.v s ⟨0,(10^24),0,1⟩) (BoundCore.v_B s (10^24)))))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
section

/-!
# A tensor profile with a height obstruction

Combine the diagonal estimates with the geometric price bounds and
transference. Cube amplification then provides the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/-- A tight conic profile with a height obstruction on each number field containing `i`. -/
theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

end

-- OAI.NumberTheory.ABC.HeightPrice.Close
section

/-!
# Price input over every number field

Use the ERH construction producing both PF comparison and
archimedean obstruction over subfields of ℂ containing i.
Descend, then apply our menu result.
-/

namespace OAI.NumberTheory.ABC.HeightPrice

open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

private theorem arch_restrict (i : K →+* F) {H : ColdPrice F} (ha : ArchOnly H) :
    ArchOnly (H.restrict i) := by
  intro X _ L T hT hi hall
  apply ha L (T := i ∘ T) (by simpa [funext_iff] using hT)
    (fun x => (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..))
  intro n
  obtain ⟨E, Z, he, hE, hZ⟩ := hall n
  refine ⟨i ∘ E, i ∘ Z, funext fun x => ?_, fun w => hE (w.comap i), hZ⟩
  have he' := congrArg i (congrFun he x)
  simpa [tpow_apply] using he'

private theorem pf_restrict (i : K →+* F) {H : ColdPrice F} (hp : H.ProductFormulaAt (.id F)) :
    (H.restrict i).ProductFormulaAt (.id K) := by
  intro X _ L T hT hi s t ht
  obtain ⟨P, hP, h⟩ := hp.from_subfield i L hT hi s ht
  let Q (v : s) : (H.restrict i).Sample (.id K) t v := {
    av := (P v).2.av.comp i.injective
    price := (P v).2.price.restrict i (fun _ => rfl)
    av_map := hP v
    upper := by
      intro X _ M T hi'
      exact (P v).2.upper (T := i ∘ T) M hi' }
  exact ⟨Q, h⟩

open IntermediateField in
theorem exists_price : HasPrice := by
  intro K _ _
  -- Embed, then adjoin i.
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F := f.fieldRange
  let G := ℚ⟮Complex.I⟯
  let B := F ⊔ G
  have : FiniteDimensional ℚ F := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ G := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  let C := B.toSubfield
  have : NumberField C := show NumberField B from .mk
  have hI : Complex.I ∈ C :=
    (show G ≤ B from le_sup_right) (mem_adjoin_simple_self ℚ Complex.I)
  let i : K →+* C :=
    ((inclusion (show F ≤ B from le_sup_left)).comp f.equivFieldRange.toAlgHom).toRingHom
  -- Both properties for one price.
  obtain ⟨H, ha, htp⟩ := exists_of_heightObstruction heightObstruction C hI
  have hp : H.ProductFormulaAt (.id C) := Envelope.thermalize H (archOnly_height ha) htp
  exact ⟨H.restrict i, menu (arch_restrict i ha), pf_restrict i hp⟩

end OAI.NumberTheory.ABC.HeightPrice

end

-- OAI.NumberTheory.ABC.Cost.Main
section

/-!
# Price obstruction (ABC §§9–12)

Statement: `ABC.Cost.Data`.
Assembly by component interfaces: `ABC.Cost.FinalAssembly`.
Here we discharge those interfaces.
-/

namespace OAI.NumberTheory.ABC.Cost

/-- Price with menu and recovery. -/
theorem prices (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩

/-- Price jump at a single winning label
(Lemma `lem:price-jump` for effective abc in stack form). -/
theorem price_jump : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation

/-- Transport and saving are incompatible (`assembly:impossible`). -/
theorem no_transport : NoTransport :=
  noTransport_of prices boundSpec price_jump

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.FiniteObstruction
section

/-!
# The finite obstruction theorem

Combining assembly (§§5–8) with the tensor price argument (§§9–12).
-/

namespace OAI.NumberTheory.ABC

/-- Finite obstruction (§2; for the precise version see `ABC.Obstruction`). -/
theorem finite_obstruction : FiniteObstruction :=
  Assembly.reduction Cost.no_transport

end OAI.NumberTheory.ABC

end
