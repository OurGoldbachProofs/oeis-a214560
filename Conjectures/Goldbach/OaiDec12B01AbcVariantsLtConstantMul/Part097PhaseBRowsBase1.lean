import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part052BoundCore
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part024DSLLift
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part036MesoSpec
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part053Jobs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part054DSLGrid
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part072SocketCharge
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part088SoupCalculus

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.total_apply
    {Row A : Type*} [AddCommMonoid A] (f : Row → A) (m : Multiset Row) :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.total f m = (m.map f).sum := rfl

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile
section

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, Diagonal assembly (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

/-! ## Canonical serialization of sparse vectors -/

namespace Sparse

variable {C : Type} {n b : ℕ}

/-- Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

/-- The coordinate sequence maps onto the nonzero support. -/
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)

theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)

theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]

end Sorted

theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

/-- Group row-count bound. -/
abbrev block := s.B (((10^200)^4*10^150))
/-- Upper bound on packets per group. -/
abbrev packetLimit := s.B (((10^200)^4*10^160))
/-- Bit length budget for packet amounts. -/
abbrev amountFuel := s.B (10^220)
/-- Total volume (number of packets) budget. -/
def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

/-- Extra public coordinates: cardinality, exponent, negative exponent. -/
abbrev Extra := Option Bool

def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne

/-- Supply a fixed charge from one pid. -/
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      simp [publicSum, Jobs.total_apply]
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]

theorem allows_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]

theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [allows_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩

theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _

/-- One small group has a short sequence of packets. -/
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact (Nat.le_trans (BoundCore.R_add s true (load (A.charges m)) 3 ⟨0,(((10^200)^4*10^150) + 10^200),0,1⟩
      1 1 (BoundCore.R_trans true (load (A.charges m)) (m.card * fuel s) (BoundCore.v s ⟨0,(((10^200)^4*10^150)
      + 10^200),0,1⟩) (Soup.FastData.load_charges A.data m) (by
        exact BoundCore.R_mul s true m.card (fuel s) ⟨0,(((10^200)^4*10^150)),0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.R_trans
          true m.card (block s) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩) hm (BoundCore.R_of_eq true
          (s.B (((10^200)^4*10^150))) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^150)))))
          (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200)))))
      (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^150) + 10^200),0,1⟩)
      (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,0,3⟩ ⟨0,(((10^200)^4*10^150) + 10^200),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^150) + 10^200),0,2⟩ ⟨0,(((10^200)^4*10^160)),0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B (((10^200)^4*10^160))) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^160))))))
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact (Nat.le_trans (BoundCore.R_trans true (A.exponent m).natAbs (m.card * 2 ^ fuel s) (Nat.pow 2 (BoundCore.v
          s ⟨0,(10^200),0,2⟩)) (Soup.FastData.exponent_bound A.data m) (by
            exact BoundCore.L_mul s true m.card (2 ^ fuel s) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans true
              m.card (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩)) (Nat.pow 2 (BoundCore.v
              s ⟨0,(10^200),0,1⟩)) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s
              ⟨0,0,1,(((10^200)^4*10^150))⟩)) hm (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (Nat.pow
              2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩)) (BoundCore.L_B s (((10^200)^4*10^150)))))
              (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^4*10^150))⟩ ⟨0,(10^200),0,1⟩
              (by decide +kernel))))) (by
                exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi
                  s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
                  (BoundCore.v_B s (10^200)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,(10^200),0,2⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩)
              (BoundCore.v_B s (10^220))))))
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (Nat.le_trans (BoundCore.R_trans true (A.charges m a).natAbs (m.card * (fuel s * 2 ^ fuel s)) (Nat.pow
        2 (BoundCore.v s ⟨0,(10^200),0,3⟩)) (Soup.FastData.charges_bound A.data m a) (by
          exact BoundCore.L_mul s true m.card (fuel s * 2 ^ fuel s) ⟨0,(10^200),0,1⟩ 1 2 (BoundCore.R_trans
            true m.card (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩)) (Nat.pow 2 (BoundCore.v
            s ⟨0,(10^200),0,1⟩)) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
            hm (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
            (BoundCore.L_B s (((10^200)^4*10^150))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
            s ⟨0,0,1,(((10^200)^4*10^150))⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (by
              exact BoundCore.L_mul s true (fuel s) (2 ^ fuel s) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans
                true (fuel s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(10^200)⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩))
                (BoundCore.R_of_eq true (s.B (10 ^ 200)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(10^200)⟩))
                (BoundCore.L_B s (10^200))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(10^200)⟩
                ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (by
                  exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi
                    s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s
                    ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt
        (BoundCore.lt_of_dom s ⟨0,(10^200),0,3⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩)
            (BoundCore.v_B s (10^220))))))
    · rw [Int.natAbs_natCast]; exact (Nat.le_trans (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
        hm (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
        (BoundCore.L_B s (((10^200)^4*10^150))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
        s ⟨0,0,1,(((10^200)^4*10^150))⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩)
            (BoundCore.v_B s (10^220))))))
    · simpa
    · exact h

/-- Total serialized length budget, from **net** charges in each key group. -/
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  allows : A.Admits x (A.net p)

theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.allows_iff ..).mp h.allows).2.2.2

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h

theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1

theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)

theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm

theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)

set_option maxRecDepth 5000 in
/-- Each nonempty fiber can be decoded separately. -/
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩

theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2

theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.allows⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl

theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl

theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        (2:ℝ) ^ A.temperature p.val * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => (2:ℝ) ^ A.temperature p)
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]

end Starter

/-! ## Encoding budget and profile entropy -/

/-- Bits per packet slot. -/
abbrev tape := s.B (10^230)
/-- Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-- Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}

/-- Terminals for a job of this length. -/
def terminals (n : Index s) := (n.val+1) * tape s

theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

namespace Starter

variable (A : Starter s)

theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (Capsule.volume p) (tape s) ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,3⟩
          ⟨0,(10^230),0,1⟩ (BoundCore.R_trans true (Capsule.volume p) (quota s) (BoundCore.v s ⟨1,((10^100
          - 1)*((10^200)^4*10^100)),0,3⟩) h.volume (by
            exact BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) ⟨0,0,0,3⟩ ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
              (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (by
                exact BoundCore.R_mul s true s.N (s.B (peak - gap)) ⟨1,0,0,1⟩ ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
                  (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                  true (s.B (peak - gap)) (BoundCore.v s ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩) (BoundCore.v_B
                  s ((10^100 - 1)*((10^200)^4*10^100))))))) (BoundCore.R_of_eq true (s.B (10 ^ 230)) (BoundCore.v
          s ⟨0,(10^230),0,1⟩) (BoundCore.v_B s (10^230)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨1,((10^100 - 1)*((10^200)^4*10^100) + 10^230),0,3⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
      (by decide +kernel))) (by
        exact BoundCore.R_mul s false s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
          (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
          false (s.B recutIndex) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
          (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)))))))

theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (fuel s + (3 * 1 + 1))) 5 ⟨0,(10^200),0,6⟩ 6 1 (by
        exact BoundCore.R_mul s true 3 (fuel s + (3 * 1 + 1)) ⟨0,0,0,3⟩ ⟨0,(10^200),0,2⟩ (BoundCore.R_of_eq
          true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (fuel s) (3
          * 1 + 1) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
          (BoundCore.v_B s (10^200))) (BoundCore.R_trans true (3 * 1 + 1) (BoundCore.v s ⟨0,0,0,4⟩) (BoundCore.v
          s ⟨0,(10^200),0,1⟩) (BoundCore.R_add s true (3 * 1) 1 ⟨0,0,0,3⟩ 3 1 (by
            exact BoundCore.R_mul s true 3 1 ⟨0,0,0,3⟩ ⟨0,0,0,1⟩ (BoundCore.R_of_eq true 3 (BoundCore.v
              s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
              (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,4⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))))
      (BoundCore.R_trans true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq
      true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩
      ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,7⟩
      ⟨0,(10^210),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 210)) (BoundCore.v s
      ⟨0,(10^210),0,1⟩) (BoundCore.v_B s (10^210))))))

theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 210) + (7 * amountFuel s + 37)) 1 ⟨0,(10^220),0,9⟩
      9 1 (BoundCore.R_add s true (s.B (10 ^ 210)) (7 * amountFuel s + 37) ⟨0,(10^220),0,1⟩ 1 8 (BoundCore.R_trans
      true (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq
      true (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩) (BoundCore.v_B s (10^210))) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(10^210),0,1⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (BoundCore.R_add
      s true (7 * amountFuel s) 37 ⟨0,(10^220),0,7⟩ 7 1 (by
        exact BoundCore.R_mul s true 7 (amountFuel s) ⟨0,0,0,7⟩ ⟨0,(10^220),0,1⟩ (BoundCore.R_of_eq true
          7 (BoundCore.v s ⟨0,0,0,7⟩) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true (s.B (10 ^ 220))
          (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.v_B s (10^220)))) (BoundCore.R_trans true 37 (BoundCore.v
      s ⟨0,0,0,37⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq true 37 (BoundCore.v s ⟨0,0,0,37⟩)
      (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,37⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel))))))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(10^220),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^220),0,10⟩
      ⟨0,(10^225),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 225)) (BoundCore.v s
      ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225))))))

theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B (10 ^ 225)) 1 ⟨0,(10^225),0,2⟩ 2 1 (BoundCore.R_add
      s true (fuel s) (s.B (10 ^ 225)) ⟨0,(10^225),0,1⟩ 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v
      s ⟨0,(10^200),0,1⟩) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v
      s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,1⟩
      ⟨0,(10^225),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s
      ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
      s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^225),0,3⟩ ⟨0,(10^230),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (10 ^ 230)) (BoundCore.v s ⟨0,(10^230),0,1⟩) (BoundCore.v_B s (10^230))))))

/-- Serialize the key again for each packet, padding with zeros. -/
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]

theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩

private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)

/-- The compression error allows paying for all profiles. -/
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact (Nat.le_trans (by
        exact BoundCore.L_pow s true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (quota
          s) ⟨0,(10^225),0,4⟩ ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,3⟩ (BoundCore.R_trans true (Nat.card
          A.Key * (packetLimit s * Nat.card A.Packet) + 1) (Nat.pow 2 ((BoundCore.v s ⟨0,(10^225),0,3⟩).add
          1)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,4⟩)) (BoundCore.L_add (Nat.card A.Key * (packetLimit
          s * Nat.card A.Packet)) 1 (BoundCore.v s ⟨0,(10^225),0,3⟩) (by
            exact BoundCore.L_mul s true (Nat.card A.Key) (packetLimit s * Nat.card A.Packet) ⟨0,(10^225),0,1⟩
              1 2 (BoundCore.R_trans true (Nat.card A.Key) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩))
              (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,1⟩)) (BoundCore.R_trans true (Nat.card A.Key) (2
              ^ fuel s) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩)) (card_le A.data.key_fast) (by
                exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi
                  s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
                  (BoundCore.v_B s (10^200))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s
              ⟨0,(10^200),0,1⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (by
                exact BoundCore.L_mul s true (packetLimit s) (Nat.card A.Packet) ⟨0,(10^225),0,1⟩ 1 1
                  (BoundCore.R_trans true (packetLimit s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^160))⟩))
                  (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,1⟩)) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160)))
                  (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^160))⟩)) (BoundCore.L_B s (((10^200)^4*10^160))))
                  (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^4*10^160))⟩
                  ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true (Nat.card A.Packet)
                  (2 ^ s.B (10 ^ 225)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,1⟩)) (card_le (packet_fast
                  A)) (by
                    exact BoundCore.L_pow s true 2 (s.B (10 ^ 225)) ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩ (BoundCore.L_lit_hi
                      s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v
                      s ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225))))))) (BoundCore.R_trans true 1 (Nat.pow
          2 (BoundCore.v s ⟨0,0,0,0⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,3⟩)) (BoundCore.L_lit_hi
          s 1 0 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,0⟩
          ⟨0,(10^225),0,3⟩ (by decide +kernel)))))) (BoundCore.R_two true ((BoundCore.v s ⟨0,(10^225),0,3⟩).add
          1) (BoundCore.v s ⟨0,(10^225),0,4⟩) (BoundCore.R_add s true (BoundCore.v s ⟨0,(10^225),0,3⟩)
          1 ⟨0,(10^225),0,3⟩ 3 1 (Nat.le_refl (BoundCore.v s ⟨0,(10^225),0,3⟩)) (BoundCore.R_trans true
          1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩
          (by decide +kernel))))))) (by
            exact BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) ⟨0,0,0,3⟩ ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
              (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (by
                exact BoundCore.R_mul s true s.N (s.B (peak - gap)) ⟨1,0,0,1⟩ ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
                  (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                  true (s.B (peak - gap)) (BoundCore.v s ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩) (BoundCore.v_B
                  s ((10^100 - 1)*((10^200)^4*10^100))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt
      (BoundCore.lt_of_dom s ⟨1,((10^100 - 1)*((10^200)^4*10^100) + 10^225),0,12⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
      (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (volume s) ⟨0,0,0,1⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
          (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (by
            exact BoundCore.R_mul s false s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
              (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
              false (s.B recutIndex) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
              (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99))))))))

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

end
end
end
