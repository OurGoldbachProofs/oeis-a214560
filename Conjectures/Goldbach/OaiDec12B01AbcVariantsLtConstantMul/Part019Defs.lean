import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.DeriveFintype
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part005LogPrice

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
section

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

/-- Completed algebraic closure; reduces to `ℂ`/`PadicComplex`.
As usual with Mathlib's completion, watch out for diamonds for `SMul ℚ` and
`Algebra ℤ`. E.g., `eval₂` with `Int.castRingHom` may work better than `aeval`
for integer coefficients. -/
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]

section
variable (p : Option Nat.Primes)

instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance

instance : CharZero (closureAt p) := by cases p <;> infer_instance
instance : CharZero (completedAt p) := by cases p <;> infer_instance

instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance

instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance

instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance

lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom

lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl

@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]

lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

/-- For losses at archimedean places only. -/
def arch (c : ℝ) : ℝ := if v.base = none then c else 0

@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h

lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp

lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma base_comap : (w.comap f).base = w.base := rfl

lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl

lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl

end

/-- The domain of monotonicity we use: place costs dominated by summable functions
on rational places. -/
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩, add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)

def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field

namespace Stage

variable {K}

instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd

instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩

instance : Preorder (Stage K) := Preorder.lift field

instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith

end
end

-- OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec
section

/-!
# Paper 1, thm:S (two-gate sensor principle)

See the final declaration `SensorPrinciple`.

We also prove a different, single-gate variant (Tensor.Sensor) in the
library. The present statement is to include, specifically, the result as
given in the paper (including its constants). Here and below the word
include allows strengthening.

-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker

/-! ## Parameters and geometry -/

abbrev lg := Real.logb 2

structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ

namespace Levels
variable (p : Levels)

def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
def γ : ℝ := p.G / lg p.k
def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
def R : ℝ := 10^6 * p.P * p.A / p.η

/-- We allow real scale, b and h. -/
structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100

end Levels

def ht (γ : ℝ) := Real.sqrt (γ + γ^2)

inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype

open Site

def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]

abbrev Label := { I : Finset Site // 2 ≤ I.card }
abbrev Leg (I : Label) := { s // s ∈ I.val }

scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))

/-- Half-perimeter of the label, by shapes (at the stated small positive slope).

* At most three sites: maximum half-perimeter of inscribed triangle
  (allow degenerate, including repeated vertices).
* Four or five: a triangle if missing a chord end, trapezoid if missing
  a rail end, rectangle otherwise.
-/
def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ

/-! ## Copy format -/

/-- One alphabet per set of sites: this just combines all labels there,
using the product basis. The two gates are indexed by `i : Bool` (`false`
left, `true` right). Out/In on memory refer to outer/inner port. -/
structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ

namespace Shape
variable {p : Levels} (s : Shape p)

abbrev Symbol (I : Label) := Fin (s.alphabet I)
abbrev Entry := ∀ I, Leg I → s.Symbol I
abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val

def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩

/-- Entry in product of shared labels. -/
def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0

def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
def baseline : ℝ := lg s.N + lg s.M + lg p.J

structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price

abbrev State (i) := Fin (s.state i)
abbrev Mid := Fin s.middle
abbrev Out (i) := Fin (s.memOut i)
abbrev In (i) := Fin (s.memIn i)

abbrev Row (i) := s.State i × s.Out i
abbrev Col (i) := s.Mid × s.In i
abbrev StatePair := ∀ i, s.State i
abbrev Memory := ∀ i, s.Out i × s.In i
abbrev Seam := s.StatePair × s.Memory
abbrev Route := s.Seam × (Bool → Fin p.J)

/-- Indices available to the stop besides outsideal indices. -/
def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J

def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)

abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
/-- Both gates with outer ports as row. -/
abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R

section
variable {R : Type} [CommSemiring R]

def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)

def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)

def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t

end

/-! ## Cell-sum seam test -/

/-- Cell sizes (ignore zero-sized terms). -/
structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D

abbrev Cell.N (c : Cell) := Bool → Fin c.n
abbrev Cell.U (c : Cell) := Bool → Fin c.r
abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D

structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R

def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)

structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N

def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z

def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f

/-! ## Families and height charges -/

structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)

instance {E : Type} [Field E] (t : s.Family E) : Finite t.Param := Family.finite t

namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)

def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)

def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d

def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family

/-! ## Good operation and tree of transfers -/

/-- Gauges from a new family to current coordinates. -/
structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ

def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose

def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))

/-- Rank cost at most r. -/
def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)

/-- A current copy is the new one plus rank correction plus small error. -/
def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)

variable {E : Type} [Field E]

/-- Good operation (pad a missing summand by a copy with zero stop). -/
def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2

/-- Continuation after simultaneous test. `pre` is rank charge so far. -/
def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))

def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))

variable [NumberField E]

/-- One transfer test stage.

We ask only for simultaneous tests on two ordinary integer parameter
tuples. H and d are even allowed to vary with the test. `j` counts the
bridge, if taken (1-based). -/
def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))

def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))

end Shape

/-- The two-gate sensor principle (paper 1, thm:S), allowing the
strengthenings:

* use just pairs of integer parameter tuples for the transfer test;
* no size conditions called controlled are needed;
* places can span different base places and their numbers needn't stay bounded;
* no uniform upper bound for height charges or positive lower bound
  for masses;
* terminal moves allowed at finite places too;
* number field may be arbitrary and vary;
* only lower inequality on target price needed. -/
def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec
section

/-! # Relating the sensor target condition to flat prices

The sensor theorem in `Spec` uses exactly the stated width rule for
pricing the target; in particular it doesn't use a flat-price function.
For completeness we address an identification subtlety:

The text takes the supremum price over the plane and invokes a result
that this price is given by width on shared labels. To see that our
proof assistant result covers the sensor theorem **also with the premise
interpreted literally by this supremum**, all we need is that this
supremum on the target is at most the width-formula price. We give
a formal proof of this bound (`FlatBound`). Indeed the sensor theorem
here requires only the lower bound on price. No assumption, e.g. that
some flat price exists. Nor is identification of an exact supremum
needed. We do not claim a construction of spectral flats.

## Price interface

We quantify over prices satisfying just these defining properties of
ordinary flat prices (cf. the preprint on abelian varieties cited by
paper 1 at the start of S). Use **exponential** units: our value
is `ρ = 2^h` if the log-price is `h`. Thus translating the bound back:
any real or extended-real log-price gives `h(Y) ≤ s.price`, so their
supremum does too.

1. Format is given by a planar layout. These are exactly arrays with
   indices distributed to sites, allowing grouping and trivial factors.
   We use only nonempty finite formats. See `Layout`, and
   `Layout.legEquivOn` for equivalence with product over sites (layout
   support is finite). For any finite set of at least two sites,
   formats supported there, including when sites aren't used, are priced
   compatibly by one spectral point: `ρ^(1/a)` where `a > 0` is fixed
   per site set. We take just these defining axioms, without assuming
   `a` equal to width:
   - `ρ` zero on zero.
   - Multiplicativity of `ρ` for finite tensor products. (Equivalently
     multiplicativity of `ρ^(1/a)` on each fixed site set, since
     powers respect products and `a > 0`; empty tensor product is a
     nonzero simple tensor of spectral value one.)
   - Monotonicity of `ρ` under local linear maps. The product of matrices
     at sites is precisely `Layout.Res`: see `Layout.Pure.factor_nonempty`
     for representing any pure kernel on a chosen nonempty finite site set
     containing layout supports by local factors there.
     This condition also builds in compatibility with grouping and trivial
     factors: mutually restrictive arrays must have the same price.
   - Additivity of `ρ^(1/a)` for direct sums on this site set. We ask it
     just for nonempty finite families of tensors with common layout.
     To take that direct sum we append a summand label to every site of
     the site set; all labels have to agree.
2. Binary wire has `ρ = 2^distance`. This includes coincident endpoints,
   then just a nonzero one-site tensor.

So this interface includes ordinary flat prices, by definition (it doesn't
matter if it also includes other prices).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open scoped Classical

def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0

/-- Weak flat price in exponential units. Values outside nonempty finite
formats don't matter. -/
structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y

/-- All such flat prices on the sensor target are bounded by the
width-formula price. Hence the same holds of any supremum over flat
prices as in paper 1. -/
def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
section

/-!
# Ordinary flat prices for arithmetic transfer in EP

These definitions are for Paper 3 (EP, e and π) transfer results,
also Paper 4's specialized transfer. For ordinary flat prices we use
`SensorTwo.FlatTest` (also applicable in Paper 1). As we'll detail
separately, these are exactly ordinary flat prices: the direct sum convention
with common formats is harmless by zero-padding; the axioms force all normalizations.
`FTP` is an upper bound on price, i.e., the supremum of log prices.
We use it at nonempty finite layouts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

/-- One shared label, nonempty finite support, size ≥ 2 as in EP. -/
structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size

namespace Label

variable (l : Label)

instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩

abbrev Index := ↥l.S → Fin l.size

def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _

def tensor : l.Index → ℤ :=
  shared _ _ _

def cost : ℝ :=
  width l.S * Real.logb 2 l.size

end Label

/-- Product of finitely many shared labels (possibly overlapping).
E.g., use `t.Y` for the entries; `t.cost` for price (justified separately).
Open `Classical` for `Fintype t.Index` as needed. -/
structure Target where
  n : ℕ
  label : Fin n → Label

namespace Target

variable (t : Target)

abbrev Index := ∀ i, (t.label i).Index

def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout

def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor

def cost : ℝ := ∑ i, (t.label i).cost

def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)

end Target

lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact ite_eq_left ‹_›
  · exact (hi rfl).elim

lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)

end OAI.NumberTheory.Transcendence.Tensor.Flat

end
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments. -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Inverse operation, 0 at bot. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

/-- Disjoint support at **each** of the sites `s`. -/
def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

/-- Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations. -/
structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T

/-- Price on an arbitrary site type. -/
structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

/-- Real value, default zero for the zero tensor. -/
def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

/-- Price on the plane. -/
abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

/-- Trivial absolute value of a field. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

/-- Cold plane price, homogeneous in position. -/
structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end
end
