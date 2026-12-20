import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
section

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- Extract a coefficient with the exponent before the polynomial. -/
abbrev coeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) : R :=
  AddMonoidAlgebra.coeff p m

theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]

@[simp] public theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]

theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m

@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m

theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p

theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p

theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]

theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a

theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p

theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p

end MvPolynomial

end

-- OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
section

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

/-- Index of monomials in `σ` of degree at most `d`. -/
structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d

variable {σ τ : Type*} {d : ℕ}

namespace Mon

theorem ext {x y : Mon σ d} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩

@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl

theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext

def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩

instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm

instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq

instance : Inhabited (Mon σ d) := ⟨0⟩

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

/-- Column of monomial evaluations up to degree `d`. -/
def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Coefficient matrix of a polynomial substitution on two lists of monomials. -/
def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)

variable [Fintype σ]

/-- Affine map as a row family of polynomials. -/
def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)

/-- Affine map acting covariantly on evaluation columns. -/
def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)

end OAI.NumberTheory.Transcendence.PolyAction

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
section

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
 theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)

theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]

theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]

variable (n k)

theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm], add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]

theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [ite_eq_right hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]

@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]

@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]

theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply

theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]

theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]

theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]

theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]

section Support
variable {k n p}

theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩

theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)

variable (k p)

theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))

theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)

end Support

section Taylor

theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p

/-- Multivariate Taylor formula. -/
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]

theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b

theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b

theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b

theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl

end Taylor

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]

theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl

theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl

theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b

theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]

theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]

theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..

theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]

theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)

end Translate

end MvPolynomial

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
section

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)

lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h

lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h

lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)

lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)

lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)

open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩

lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h

/-- Add one variable at a time. -/

theorem Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize AddMonoidAlgebra.coeff p d = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    change e ∈ (eval₂Hom φ x (C a)).support → _
    rw [eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)

/-- Lift an output monomial to a related input monomial. -/
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h

section Weight

variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}

lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h

lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h

end Weight

lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff

lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h

lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))

lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]

lemma Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

lemma Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))

lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree

end MvPolynomial

end
end

-- OAI.NumberTheory.ABC.Residual.HassePower
section

/-!
# Power divisibility of low Taylor coefficients

Supports §4 of the ABC manuscript. In taking a Taylor coefficient through
order `n` of a product, a positive-degree contribution can come from at most
`n` factors. In particular a factor `g^b` in the original polynomial leaves
a factor `g^(b-n)` in the coefficient. One can impose these simultaneously
(without coprimality). We prove the underlying statement for coefficients of
arbitrary products, then specialize to Hasse derivatives.
-/

section

namespace OAI.NumberTheory.ABC.Residual

open MvPolynomial

variable {R σ ι : Type*} [CommSemiring R]

/-- Taking a coefficient of degree `d` in `g^b` can cost at most `d` copies
of the constant coefficient of `g`. -/
theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      rw [map_zero, ← constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)

/-- Simultaneous version of `dvd_coeff_pow`. Applies to a product of powers
times an arbitrary polynomial, with no coprimality assumptions. -/
theorem dvd_coeff_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, constantCoeff (g i) ^ (b i - n)) ∣ ((∏ i ∈ s, g i ^ b i) * r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))

/-- The factors left after taking a Hasse derivative through order `n`. -/
theorem dvd_hasse_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, g i ^ (b i - n)) ∣ hasse k ((∏ i ∈ s, g i ^ b i) * r) := by
  simp only [← coeff_hasseSeries, map_mul, map_prod, map_pow]
  simpa only [constantCoeff_eq, coeff_hasseSeries, hasse_zero, LinearMap.id_coe, id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk

end OAI.NumberTheory.ABC.Residual

end
end

-- OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
section

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

private lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)

/-- Homogenize a monomial by including one extra variable. -/
def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]

@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl

theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]

variable {R S : Type*}

section

variable [CommMonoid R] [CommMonoid S]

lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]

lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]

lemma evalVec_smul (a : R) (x : σ → R) (m : Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m := by
  simp only [evalVec, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

end

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

/-- Coordinates up to degree `d`; ignores higher terms. -/
def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm

lemma coeffVec_map (f : R →+* S) (p : MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m) := by
  funext m
  exact coeff_map_apply f p m.val

variable [Finite σ]

/-- Polynomial from coordinates. -/
def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)

lemma map_fromCoeffs (f : R →+* S) (c : Mon σ d → R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)) := by
  simp only [fromCoeffs_apply, map_sum, map_monomial]

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c

lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c

lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]

lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]

end OAI.NumberTheory.Transcendence.PolyAction

end
end
end
