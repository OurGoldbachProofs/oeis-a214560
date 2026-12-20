import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part023DiskWindow
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part036MesoSpec

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup
section

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over pins.
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called charges. (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same outsideal `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace Multiset

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}

def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

variable [Finite α]

theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective

theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]

end Multiset

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- See file header. -/
structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  /-- Sparse charges emitted by each row -/
  charge : Row → Coord → ℤ
  /-- Sparse charges emitted by the input -/
  extCharge : s.pid → Bool → Coord → ℤ
  /-- Threshold a total charge must not exceed (0 or 1) -/
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

namespace Soup

instance {s : Scale} (t : Soup s) : Finite t.Row := row_fin t
instance {s : Scale} (t : Soup s) : Finite t.Coord := coord_fin t
instance {s : Scale} (t : Soup s) : Nonempty t.Coord := coord_ne t
instance {s : Scale} (t : Soup s) : Finite t.Key := key_fin t

variable {s : Scale} (S : Soup s)

def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod

structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat

abbrev Config (x : s.Input) := {m // S.Valid x m}

instance (x : s.Input) : Finite (S.Config x) :=
  Multiset.finite_of_cardBound S.cap (fun _ h => h.size)

def term (m : Multiset S.Row) : ℝ :=
  (2 : ℝ) ^ (S.exponent m) * S.weights m

def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0

open Classical in
def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)

open Classical in
/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})

structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)

theorem val_by_pin (x : s.Input) :
    S.val x = ∑ i : Fin (s.D+1), (2 : ℝ) ^ (-(i.val : ℤ)) * S.pinCounts x i.val := by
  let := Fintype.ofFinite (S.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have : ∃ i : Fin (s.D + 1), S.exponent m.val = -(i.val : ℤ) := by
    have h := m.property.hi
    have h' := m.property.lo
    exact ⟨⟨(- S.exponent m.val).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, hi⟩ := this
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left hi, term, hi]
  · intro j _ hj
    rw [ite_eq_right (by omega), Int.cast_zero, mul_zero]

end Soup

namespace Scale

variable (s : Scale)

abbrev Pin := Fin (s.D+1)

abbrev Cables := Fin s.L → Fin s.n → Bool

/-- Flip pid in one hypercube dimension. -/
def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j

theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]

/-- Each cable is shared by its two processors in reverse order. -/
def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev

abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}

end Scale

/-- See file header. -/
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host

variable {s : Scale} (F : Host s)

def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)

def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, (2 : ℝ) ^ (-(i.val : ℤ)) * F.pinCounts x i

/-- To show `F.val x = 1 + S.val x` (for diagonalization), it suffices to check
integer pin counts. -/
theorem val_eq_one_add (S : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : s.Pin) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [ite_eq_right (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]

end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskCable
section

/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map

variable (s : Scale)

theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [ite_eq_left rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])

theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q

def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))

theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective

def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩

theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]

variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))

def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)

theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))

def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive

theorem joinCables_flip_stub (p : s.pid) (i : Fin s.L) (j : Fin s.n) :
    (s.joinCables hp).flip (embedDart p (s.cableStub hp p (i,j))) =
      embedDart (s.neighbor p i) (s.cableStub hp (s.neighbor p i) (i,j.rev)) :=
  join_flip_stub G (s.cableStub hp) _ _ _ _ ⟨p,i,j⟩

theorem joinCables_flip_other (p : s.pid) (d : Dart (V p))
    (hd : d ∉ Set.range (s.cableStub hp p)) :
    (s.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (s.cableStub hp) _ _ _ _ p d hd

theorem joinCables_preconn : (s.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(s.cableStub hp p (⟨0,s.L_pos⟩,⟨0,s.n_pos⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact s.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i,⟨0,s.n_pos⟩),rfl⟩

theorem not_mem_cableStub_iff (p : s.pid) (d : Dart (V p)) :
    d ∉ Set.range (s.cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by

  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (s.L*s.n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this

/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

private theorem blocks_aux (l : List (List Plane)) (h : ∀ m ∈ l, m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = (l.map area).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]

private theorem blocks {a m n : ℕ} (f : Fin (a + m*n) → Plane)
    (hz : ∀ t, t.val < a → f t = 0)
    (hs : ∀ i : Fin m, ∑ j : Fin n, (f (Fin.natAdd a (finProdFinEquiv (i,j)))).1 = 0) :
    area (List.ofFn f) =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f (Fin.natAdd a (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 :=
    funext fun i => hz _ i.isLt
  have pair (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      (⟨_,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate, smul_zero, zero_wedge, zero_add, add_zero]
  rw [(blocks_aux _ ?_).2, List.map_ofFn, List.sum_ofFn]
  · rfl
  · intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [List.sum_ofFn, Prod.fst_sum]
    exact hs i

private theorem area_rev_neg {n : ℕ} (f g : Fin n → Plane)
    (h : ∀ j, g j.rev = -f j) :
    area (List.ofFn g) = -area (List.ofFn f) := by
  have he : (List.ofFn g).reverse = (List.ofFn f).map (-·) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_ofFn, ← h]
    congr 1
    ext
    simp [Fin.rev]
    omega
  rw [← neg_neg (area (List.ofFn g)), ← area_reverse, he, area_map_neg]

theorem joinCables_limited [∀ p, Finite (V p)] : (s.joinCables hp).Limited (s.N*s.L) := by
  let d (pi : s.pid × Fin s.L) (j : Fin s.n) :=
    embedDart (V := V) pi.1 (s.cableStub hp pi.1 (pi.2,j))
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by simp [pid,N])
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] Fin (s.N*s.L) → ℚ := {
    toFun := fun x k => ∑ j, x (d (e.symm k) j)
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  refine ⟨test, ?_⟩
  intro u hu hk
  let row p := u ∘ embedDart p
  let atTerm (p) (t) := row p ((hp p).root t, 0)
  let cableArea p i := area (List.ofFn fun j => u (d (p,i) j))
  have tested pi : ∑ j, (u (d pi j)).1 = 0 := by
    have : ∑ j, (u (d (e.symm (e pi)) j)).1 = 0 := congrFun hk (e pi)
    rwa [e.symm_apply_apply] at this
  have cancel p i : cableArea (s.neighbor p i) i = -cableArea p i := by
    apply area_rev_neg
    intro j
    convert hu.neg (d (p,i) j) (by simp) using 1
    simp [d,s.joinCables_flip_stub]

  have pre p t (ht : t.val < a) : atTerm p t = 0 := by
    let port := ((hp p).root t, (0 : Port))
    apply hu.zero (embedDart p port) (by simp)
    have other : port ∉ Set.range (s.cableStub hp p) := by
      refine (s.not_mem_cableStub_iff ..).mpr (fun _ t' h => ?_)
      have : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans h)
      exact this ▸ ht
    rw [s.joinCables_flip_other hp p port other]
    simp [port]
  have panelArea p : totalArea (row p) = ∑ i, cableArea p i := by
    rw [(hp p).disk, List.map_ofFn]
    · exact blocks (atTerm p) (pre p) (fun i => tested (p,i))
    · constructor
      · exact fun v => hu.sum ⟨p,v⟩
      · intro port hm
        have other : port ∉ Set.range (s.cableStub hp p) := by
          rintro ⟨ij,rfl⟩
          exact hm (List.mem_ofFn.mpr ⟨s.cableTerm a ij.1 ij.2,rfl⟩)
        dsimp only [row,Function.comp_apply]
        rw [← s.joinCables_flip_other hp p port other]
        exact hu.neg _ (by simp)
  rw [totalArea_sigma]
  change ∑ p, totalArea (row p) = 0
  simp only [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let perm : Equiv.Perm s.pid := ⟨(s.neighbor · i),(s.neighbor · i),
    fun p => s.neighbor_neighbor p i, fun p => s.neighbor_neighbor p i⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv perm _ _ (fun p => (cancel p i).symm)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs
section

/-!
# Grouping multisets into jobs

A job executed in a local state produces rows. The encoding is
injective per job execution; rows are tagged by a key. Thus the
executions of a finite set of jobs at distinct keys can be recovered
from the unordered multiset of rows in the aggregate. We give
decoding and summation lemmas for this situation.

This is used in changing the scale of the cut in the tensor diagonal:
to decompose a Soup (sum over admissible multisets of rows) by a
profile (finite set of jobs) and a product of local state spaces,
while ensuring correctness of multiplicities.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical
open scoped BigOperators

namespace Jobs

variable {Key Row Job : Type*}

section grouping

/-- Multiset fiber at a tag. -/
def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Map to additive total of row contributions. -/
def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

variable (tag : Row → Key)

theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter

theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this

theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›

/-- Recover a grouped fiber from a sum. -/
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]

theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]

theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]

end grouping

/-!
In applications `Key` may group jobs individually (unique key per job).
Allowing multiple jobs of the same key is useful for indexing outsideal
parameters. `Distinct` enforces key uniqueness on a finite set of jobs.
-/

def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)

abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val

def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)

variable {State : Job → Type*}

structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)

namespace Faithful

variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h

theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j

theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk

theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j

  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)

/-- Aggregate recovery: profile uniqueness. -/
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]

/-- Aggregate recovery: uniqueness of all job executions. -/
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]

/--
A criterion to express a row multiset as an aggregate:
each nonempty tag fiber can be realized separately by some job.
-/
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by

    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩

/--
Re-index an aggregate sum.

For each profile passing the outsideal `outer` test, sum over
executions passing the `inner` test. `test` must certify this split
of validity for each profile (with distinct keys) and execution.
-/
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by

    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl

/--
Product variant when validity just uses the profile, with row
weights in a commutative semiring.
-/
theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]

  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))

end Faithful

end Jobs

/-! ## Profiles of capsules -/

namespace Recut

/--
A key and its nonempty bounded-length sequence of packets.
In Phase B the profile will be given by capsules, at most one per key.
-/
structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet

namespace Capsule

variable {Key Packet : Type*} {b : ℕ}

abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)

abbrev length (C : Capsule Key Packet b) := C.index.val+1

abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length

instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

/--
Encoding into a sparse multiset of rows, as an auxiliary for the
profile cardinality.
-/
def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}

theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]

theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]

theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl

/-- Count profiles by total volume, not the maximum capsule length times number of jobs. -/
theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ)
    (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * Nat.card Packet) + 1)^t := by
  let emit := fun (C : Capsule Key Packet b) (_ : Unit) => C.serialize
  have hf : Jobs.Faithful key Prod.fst emit := by
    constructor
    · intro C _ r hr; obtain ⟨_,rfl⟩ := (mem_serialize C r).mp hr; rfl
    · intro C _ hc
      have := serialize_card C
      rw [show C.serialize = 0 from hc, Multiset.card_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    · exact fun _ _ _ _ he => serialize_inj he
    · intro; exact fun _ _ _ => Subsingleton.elim ..
  let target := {m : Multiset (Key × Fin b × Packet) // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨Jobs.aggregate emit p.val (fun _ => ()), by
      simpa only [Jobs.aggregate, emit, Multiset.card_sum, serialize_card] using hv p.val p.property⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact Subtype.ext (hf.profile_eq (hd _ p.property) (hd _ q.property)
      (c := fun _ => ()) (d := fun _ => ())
      (congrArg (fun x : target => x.val) he))

  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  have h : Nat.card target ≤ (Nat.card (Key × Fin b × Packet) + 1)^t :=
    Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h

end Capsule

/-! ## Canonical presentation of bounded multisets

A vector of options lets us work with a fixed number of slots; it has
an ordering check. We parameterize by any linear order on symbols
including padding so, e.g., client code can compare encoded symbols.
-/

variable {I α : Type*} [Fintype I]

/-- Multiset of the non-padding symbols. -/
def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})

theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]

theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))

theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp

theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp [Jobs.total, AddMonoidHom.coe_mk] <;> exact Multiset.sum_singleton _

theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v

theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) :
      (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))

variable [LinearOrder I] [LinearOrder (Option α)]

theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum
  · intro j _
    cases le_total j i with
    | inl h =>
      simp only [f, ite_eq_right (not_lt_of_ge (hv h))]
      split <;> decide
    | inr h =>
      simp only [f, ite_eq_left (hi.trans_le (hw h))]
      split <;> decide
  · exact ⟨i, Finset.mem_univ _, by simp [f, hi]⟩

theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)

omit [LinearOrder (Option α)] in
private theorem exists_contents_eq_aux (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none, by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      refine ⟨Fin.cons (some a) v, ?_⟩
      rw [← hv]
      simp [contents, Fin.sum_univ_succ]

theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := exists_contents_eq_aux m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let t := Tuple.sort v
  refine ⟨(v ∘ t) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]

end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end
