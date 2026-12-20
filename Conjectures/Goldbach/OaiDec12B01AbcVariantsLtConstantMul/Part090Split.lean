import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part075Target

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Basic
section

section

namespace OAI.NumberTheory.ABC

/-- The product of the distinct prime divisors. Only positive arguments
are used in the classical abc conjecture. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Theorem A for ordinary positive integers, with one constant per
positive real exponent increment. -/
def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)

end OAI.NumberTheory.ABC

end
end

-- OAI.NumberTheory.ABC.Rational.Form
section

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ : Type} {E : ℕ}

/-- Exponent indexed by `x`, ranging from 1 through E. -/
def powIdx (x : Fin E) : ℕ := x.val + 1

lemma powIdx_pos (x : Fin E) : 0 < powIdx x := Nat.succ_pos _
lemma powIdx_le (x : Fin E) : powIdx x ≤ E := x.isLt

/-- Factorized expressions for three entries. -/
structure Form (σ : Type) (E : ℕ) where
  /-- Factors, indexed by entry and exponent respectively. -/
  g : Fin 3 → Fin E → MvPolynomial σ ℤ
  /-- Outgoing degree budgets, bounding total degree for each factor. -/
  n : Fin 3 → Fin E → ℕ
  /-- Global degree budget, bounding the sum over factors for each entry. -/
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K

/-- Multiplicity budget from Witt vanishing. -/
def quota (ε : ℝ) (T : ℕ) (x : Fin E) : ℕ :=
  ⌊T * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x)⌋₊

/-- Reduced multiplicity after reserving copies for separating Taylor coordinates. -/
def quota' (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota ε T x - 2 * J

namespace Form

variable (F : Form σ E) (ε : ℝ) (T J : ℕ)

/-- Polynomial for entry `ℓ`. -/
def a (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ powIdx x

/-- Degree budget per entry. -/
def k (ℓ : Fin 3) : ℕ :=
  ∑ x, powIdx x * F.n ℓ x

lemma k_le (ℓ : Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ

/-- Substitution budget; reduced for the first entry. -/
def mu (ε : ℝ) (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K : ℝ) - F.k 0) * (1/2 - ε)
  else F.K

/-- Product furnishing divisibility savings for one probe block. -/
def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ quota' ε T J x

/-- Degree budget for `h`; accounts full budget of each factor even if oversized. -/
def degH (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ∑ x, quota' ε T J x * F.n ℓ x

/-- Degree budget for multiples of `h` (degree in the complementary factor).
Allows slack for normalization at a target. -/
def L (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ⌈F.mu ε ℓ * T - F.degH ε T J ℓ⌉₊ + T

lemma T_le_L (ℓ : Fin 3) : T ≤ F.L ε T J ℓ := Nat.le_add_left _ _

/-- Probe row index, with a block for each entry. -/
abbrev Row (ε : ℝ) (T J : ℕ) : Type := Σ ℓ : Fin 3, Mon σ (F.L ε T J ℓ)

/-- Integral probe at a label point, supported in the row block `ℓ`.
Columns are Taylor coefficients through order J. -/
def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0

lemma S_apply (z : σ → ℤ) (ℓ : Fin 3) (r : F.Row ε T J) (j : Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl

end Form

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Base
section

/-!
# The inputs at the rational end of the proof

This file fixes symbols for classical abc triples and for a minimal set of
parameters used in the finite list argument (§4). -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

/-- A primitive abc triple, with the smaller summand first. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a ≤ b
  add : a + b = c
  cop : a.Coprime b

namespace Triple
variable (t : Triple)

/-- Enumerate the entries from 0. -/
def val : Fin 3 → ℕ := ![t.a, t.b, t.c]

/-- Logarithmic height -/
def H : ℝ := Real.log t.c

/-- Log of the radical of the triple -/
def R : ℝ := Real.log (radical (t.a * t.b * t.c))

theorem bpos : 0 < t.b := t.apos.trans_le t.ab
theorem bc : t.b < t.c := by rw [← t.add]; exact Nat.lt_add_of_pos_left t.apos
theorem cpos : 0 < t.c := t.bpos.trans t.bc
theorem one_lt_c : 1 < t.c := lt_of_le_of_lt t.bpos t.bc
theorem H_pos : 0 < t.H := Real.log_pos (by exact_mod_cast t.one_lt_c)
end Triple

/-- Shared §4 scales. `eps` denotes ε in the auxiliary estimates, i.e.
η / 100 where η is the assumed defect in the radical.
`s` is the Witt length and `k` controls the number of digits. -/
structure Param where
  eps : ℝ
  s : ℕ
  k : ℕ
  epos : 0 < eps
  ele : eps ≤ 1 / 100
  sbig : 40 ≤ eps * Real.log s
  klim : (s : ℝ) ^ 10 ≤ k

namespace Param
variable (P : Param)

/-- Fractional agreement radius -/
def rho : ℝ := 1 / (P.s : ℝ) ^ 3

/-- Cutoff used in grouping prime powers -/
def E : ℕ := ⌈3 / P.eps⌉₊

/-- An exceptional triple above the initial height threshold -/
def Bad (t : Triple) : Prop :=
  (P.k : ℝ) ^ 3 ≤ t.H ∧ t.R ≤ (1 - 100 * P.eps) * t.H

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.BaseBounds
section

/-!
# Bounds for base parameters -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param
variable (P : Param)

theorem s_pos : 0 < (P.s : ℝ) := by
  have h := P.sbig.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) P.epos.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) P.epos.le

private theorem large : 10 ^ 10 ≤ P.eps * P.s := by
  -- Split a constant off the logarithm.
  have h := Real.log_le_self (show 0 ≤ (P.s : ℝ) / 10 ^ 10 by positivity)
  rw [Real.log_div P.s_pos.ne' (by positivity), Real.log_pow] at h
  have hc : Real.log (P.s : ℝ) ≤ 100 + P.s / 10 ^ 10 := by
    linarith only [h, Real.log_le_self (show (0 : ℝ) ≤ 10 by norm_num)]
  linarith only [P.sbig, P.ele, mul_le_mul_of_nonneg_left hc P.epos.le]

theorem s_mul : 10 ^ 6 ≤ P.eps * P.s :=
  (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 10).trans P.large

theorem s_lower : 10 ^ 10 ≤ (P.s : ℝ) :=
  P.large.trans (mul_le_of_le_one_left P.s_pos.le (by linarith only [P.ele]))

theorem one_le_s : 1 ≤ (P.s : ℝ) := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans P.s_lower

theorem k_lower : (P.s : ℝ) ≤ P.k := by
  apply le_trans _ P.klim
  simpa using pow_le_pow_right₀ P.one_le_s (by decide : 1 ≤ (10 : ℕ))

theorem one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.k_lower

theorem E_le : P.E ≤ P.s :=
  Nat.ceil_le.mpr <| (div_le_iff₀' P.epos).mpr ((by norm_num : (3 : ℝ) ≤ 10 ^ 6).trans P.s_mul)

theorem rho_pos : 0 < P.rho := one_div_pos.mpr (pow_pos P.s_pos _)

theorem rho_small : P.s * P.rho ≤ P.eps / 1000 := by
  unfold rho
  rw [mul_one_div, div_le_div_iff₀ (pow_pos P.s_pos _) (by norm_num)]
  calc
    _ ≤ (P.s : ℝ) ^ 2 * (10 ^ 6) := by
      gcongr
      · nlinarith [P.one_le_s]
      · norm_num
    _ ≤ (P.s : ℝ) ^ 2 * (P.eps * P.s) := mul_le_mul_of_nonneg_left P.s_mul (by positivity)
    _ = _ := by ring

theorem rho_le : P.rho ≤ P.eps / 1000 :=
  (le_mul_of_one_le_left P.rho_pos.le P.one_le_s).trans P.rho_small

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.ListBound
section

/-!
# Length and spacing for a list of exceptional triples

`Forbidden` is our finite-list conclusion, corresponding to Proposition
`rational:finite`. It uses one master scale for the obstruction
constants (`Scale`) and the inputs set up in `Base`.
The initial threshold, list length and spacing ratio are all explicit
given `P : Param`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

variable (P : Param)

/-- Further lower bound on the digit parameter needed by the obstruction.
We take the digit parameter to be a power of two, to simplify the
choice of channel count. -/
def InScale : Prop :=
  Real.exp ((P.s : ℝ) ^ 225) ≤ P.k ∧ ∃ l : ℕ, P.k = 2 ^ l

/-- Use the Witt length itself as obstruction scale, with `k ^ 6` channels. -/
def scale : Scale where
  S := P.s
  hS := P.s_lower
  n := P.k ^ 6
  hn := one_le_pow₀ (by exact_mod_cast P.one_le_k)

/-- Exclusion bound from §3 (`zBad s (s ^ 6)`). -/
def exclusions : ℕ :=
  (8 * P.s ^ 6) ^ (2 ^ P.s)

/-- Required starting list length. -/
def length : ℕ :=
  (P.k + 1) ^ (3 * P.E) * (P.scale.N + P.exclusions)

/-- Spacing condition in the finite-list argument. -/
def Spaced {n : ℕ} (t : Fin n → Triple) : Prop :=
  ∀ i j, i < j → P.scale.separation * (t i).H ≤ (t j).H

end Param

/-- Finite-list assertion.
There cannot be this many well-spaced exceptional triples above the initial
threshold with the given defect. -/
def Forbidden : Prop :=
  ∀ P : Param, P.InScale →
    ∀ t : Fin P.length → Triple,
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.ListAux
section

/-!
# Choosing the finite-list parameters -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

theorem Spaced.strictMono {P : Param} {n : ℕ} {t : Fin n → Triple}
    (h : P.Spaced t) : StrictMono (fun i => (t i).H) := by
  intro i j hij
  apply lt_of_lt_of_le _ (h i j hij)
  exact lt_mul_of_one_lt_left (t i).H_pos P.scale.separation_gt_one

/-- Choose parameters given prescribed radical defect `η`.
First choose Witt length `s` to meet the vanishing estimates of §3.
Then choose the digit parameter `k` to meet both §4 probes and §2
obstruction requirements. No list data are needed. -/
theorem choose {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ P : Param, P.InScale ∧ 100 * P.eps = η ∧
      P.s = ⌈Real.exp (10 ^ 9 / η)⌉₊ ∧
      (P.k : ℝ) ≤ 2 * Real.exp ((P.s : ℝ) ^ 225) := by
  let s := ⌈Real.exp (10 ^ 9 / η)⌉₊
  have hs : Real.exp (10 ^ 9 / η) ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : 1 ≤ (s : ℝ) := (Real.one_le_exp (by positivity)).trans hs

  have hlog : 10 ^ 9 / η ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs

  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near
    (Real.one_le_exp (by positivity : 0 ≤ (s : ℝ) ^ 225)) (by norm_num : (1 : ℝ) < 2)
  let k := 2 ^ (l + 1)
  have hk : Real.exp ((s : ℝ) ^ 225) ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hhi.le
  let P : Param :=
    { eps := η / 100, s := s, k := k
      epos := by positivity
      ele := by gcongr
      sbig := calc
        _ ≤ 10 ^ 7 := by norm_num
        _ = η / 100 * (10 ^ 9 / η) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      klim := calc
        _ ≤ (s : ℝ) ^ 225 := pow_le_pow_right₀ hs' (by decide)
        _ ≤ Real.exp _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        _ ≤ _ := hk }
  refine ⟨P, ⟨hk, l + 1, rfl⟩, ?_, rfl, ?_⟩
  · change 100 * (η / 100) = η
    ring
  · calc
      _ = 2 * 2 ^ l := by
        change (((2 ^ (l + 1)) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Selection
section

/-!
# Choosing simultaneous targets

For a sufficiently large prime (depending on the list), distinct
primitive triples in the list have distinct base ratios.
The vanishing lemma thus keeps a sublist of targetable labels. There are
only finitely many possible sublists, so we get one that works for arbitrarily
large primes.

Statements here package the initial sublisting by digit-count pattern
and simultaneous targets. The selection of labels is
made *before* taking the probe degree parameter `T`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Filter OAI.NumberTheory.ABC.Witt Vanishing

/-- Keep a long sublist with a common pattern. -/
theorem const_sublist {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (f : Fin m → α) (h : Fintype.card α * n ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∃ a, ∀ i, f (e i) = a := by
  classical
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card α * n ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨Finset.orderEmbOfCardLe _ ha, a,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ ha i)).2⟩

/-- Remove indices mapping into an excluded set. -/
private theorem exclude {α : Type*} {m n : ℕ}
    {f : Fin m → α} (hf : Function.Injective f)
    (s : Finset α) (h : n + s.card ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∀ i, f (e i) ∉ s := by
  classical
  let bad (i) := f i ∈ s
  have hl : (Finset.univ.filter bad).card ≤ s.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  have hu : n ≤ (Finset.univ.filter (fun i => ¬ bad i)).card := by
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  exact ⟨Finset.orderEmbOfCardLe _ hu,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hu i)).2⟩

private theorem height_eq {x y : Triple} (h : x.a * y.b = y.a * x.b) : x.H = y.H := by
  have ha : x.a = y.a := by
    apply Nat.dvd_antisymm
    · apply x.cop.dvd_of_dvd_mul_right
      rw [← h]
      exact dvd_mul_right ..
    · apply y.cop.dvd_of_dvd_mul_right
      rw [h]
      exact dvd_mul_right ..
  rw [ha] at h
  have hb := Nat.eq_of_mul_eq_mul_left y.apos h
  unfold Triple.H
  rw [← x.add, ← y.add, ha, hb]

/-- Distinct ratios modulo sufficiently large primes. -/
private theorem ratios_distinct {ι : Type*} [Finite ι] {t : ι → Triple}
    (ht : Function.Injective (fun i => (t i).H)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, ((t i).b : ZMod p) ≠ 0) ∧
      Function.Injective (fun i => ((t i).a : ZMod p) / (t i).b) := by
  have h₁ : ∀ᶠ p : ℕ in atTop, ∀ i, (t i).b < p :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  have h₂ : ∀ᶠ p : ℕ in atTop, ∀ i j, (t i).a * (t j).b < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h₁, h₂] with p hp hb
  intro inst
  have hnon : ∀ i, ((t i).b : ZMod p) ≠ 0 := by
    intro i hi
    exact (Nat.not_le_of_gt (hp i)) (Nat.le_of_dvd (t i).bpos ((ZMod.natCast_eq_zero_iff ..).mp hi))
  refine ⟨hnon, ?_⟩
  intro i j hij
  apply ht
  apply height_eq
  apply Nat.ModEq.eq_of_lt_of_lt _ (hb i j) (hb j i)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
  exact (div_eq_div_iff (hnon i) (hnon j)).mp hij

namespace Param

variable (P : Param) [NeZero P.s]

/-- Target-ready at a prime and for the chosen directions. -/
def Ready {p : ℕ} [Fact p.Prime]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (t : Triple) : Prop :=
  ∀ T : ℕ, P.s ^ 6 ∣ T →
    ∃ f, TargetGood P.eps (T * (p : ℝ) ^ (P.s - 1)) c f ∧
      waeval ![(t.a : W p P.s (ZMod p)), (t.b : W p P.s (ZMod p))] f ≠ 0

/-- Choose labels which are simultaneously target-ready for all sufficiently
divisible `T` at arbitrarily large primes. -/
theorem selectTargets
    (htarget : TargetLemma)
    {n : ℕ} {t : Fin (n + P.exclusions) → Triple} (ht : P.Spaced t)
    (c : ∀ p [Fact (Nat.Prime p)], Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (hinv : ∀ p [Fact (Nat.Prime p)] i, ∃ d : Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)),
      c p i * d = 1) :
    ∃ e : Fin n ↪o Fin (n + P.exclusions),
      ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ i, P.Ready (c p) (t (e i)) := by
  have hε : 2 * (P.s : ℝ) ≤ P.eps * ((P.s ^ 6 : ℕ) : ℝ) := calc
    _ ≤ (P.eps * P.s) * P.s :=
      mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
        P.s_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_two, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_s (by decide)) P.epos.le
  have hs : 2 ≤ P.s := by
    exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 10) P.s_lower)
  have haux := htarget (ι := Fin 3)
    (by apply le_trans _ P.sbig; norm_num) hs le_rfl P.epos (P.ele.trans (by norm_num)) hε
  have hprime : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  -- Pigeonhole: enough to select a (possibly different) embedding at
  -- each sufficiently large prime.
  apply frequently_exists.mp
  refine (hprime.and_eventually (haux.and (ratios_distinct ht.strictMono.injective))).mono ?_
  rintro p ⟨hp, hgood, hratios⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, h⟩ := hgood (c p) (hinv p)
  obtain ⟨e, he⟩ := exclude hratios.2 s (Nat.add_le_add_left hs n)
  refine ⟨e, inferInstance, fun i => h _ _ ?_ ?_⟩
  · rw [← W.base_apply, map_natCast]; exact hratios.1 _
  · rw [← W.base_apply, ← W.base_apply, map_natCast, map_natCast]; exact he i

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Saving
section

/-!
# Arithmetic input on a triple of integer probes

`Saving s` exhibits divisibility savings: each of the three matrices has
a common positive integer divisor; the three divisors can be chosen
pairwise coprime, and their product exceeds (or matches) the archimedean
cost of the first matrix by a factor of at least `exp s`.

We use this *elementary* input in §4 (Integral probes and the balance
of norms). The transfer to the places of a number field happens later,
in the proof of `IntegerObstruction`.
-/

section

namespace OAI.NumberTheory.ABC.Rational

variable {Row Col : Type*}

def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))

/-- Also requiring a crude size bound for each matrix, and row support
disjointness for the first vs each of the other probes. -/
def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.Probe
section

/-!
# Statement for the arithmetic of the probes (§§4.2–3)

This interface packages the arithmetic estimates for a *single* bad
triple, with only a finite range of choices for its form. To use it on
a list, take a sublist with constant code (digit counts).

The certificate condition for the obstruction isn't included here:
it will be proved separately for the explicit Taylor-coefficient
matrices `Form.S`, assuming evaluations give the triple as specified
below, plus a suitable target.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

namespace Param
variable (P : Param)

/-- Records digit counts minus one for each factor. -/
abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)

/-- Variables: base and digits for each factor.
We pad to fixed length independently of the code. -/
abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))

/-- Ordinary Taylor order for probe columns. -/
def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊

/-- Row/column dimension and aspect bounds, for any code. -/
structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))

/-- The form and point recover a triple and yield a saving. -/
structure Encodes (F : Form P.Axis P.E) (z : P.Axis → ℤ) (t : Triple) : Prop where
  small : ∀ x, |(z x : ℝ)| ≤ Real.exp (2 * t.H / P.k)
  eval_entry : ∀ ℓ, eval z (F.a ℓ) = t.val ℓ
  good : ∀ T : ℕ, P.k ^ 2 ≤ T →
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      (F.S P.eps T (P.J T) z)

end Param

/-- Arithmetic probes for bad triples. -/
def ProbeLemma : Prop :=
  ∀ P : Param, Fintype.card P.Axis ≤ P.k ^ 2 ∧
    ∃ F : P.Code → Form P.Axis P.E,
      (∀ c (T : ℕ), P.k ^ 2 ≤ T → P.Fits (F c) T) ∧
      ∀ t, P.Bad t → ∃ c z, P.Encodes (F c) z t

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.IntegerObstruction
section

/-!
# Integer obstruction

The §2 finite obstruction in a form adapted to §4. Here the three
altertives satisfy elementary divisibility and size hypotheses,
instead of any reference to normalized places.
-/

section

namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt

/-- §2 finite obstruction for integer probes. -/
def IntegerObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ), ¬ ∃ growth : ℕ,
    ∃ᶠ T : ℕ in atTop,
      ∃ (Row Col : Type) (_ : Fintype Row) (_ : Fintype Col)
        (_ : DecidableEq Col) (_ : Nonempty Row) (_ : Nonempty Col)
        (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T ^ growth ∧
        Fintype.card Col ≤ T ^ growth ∧
        Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col) ∧
        (∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) ∧
        ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x : W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar * (T * (p : ℝ) ^ (seed.s - 1)))
            (σ.rho * (T * (p : ℝ) ^ (seed.s - 1)))

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.ResidualCondition
section

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-- Evaluate an integer polynomial at `U = Z₀^P`, with
`Z₀` the tuple of base slots of the Witt variables. -/
def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))

/-- There is a common polynomial nonvanishing at the target, and,
for each direction `ℓ`, a polynomial representative
`Φ_ℓ = (∏ e, g_{ℓe}(U)^b_e) * R`
of its jets, with controlled degrees on the residual `R`.

Here `z` is the list of integer digit points, indexing the jets.
`p^(s-1)` is called `P` and `T * P` is `D`.
-/
def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Directions
section

/-!
# The three coordinate systems (§4.5)

In direction `ℓ = 0, 1, 2`, the first coordinate of a pair `(x,y)` is
`x`, `y`, or `x+y`, respectively, and the second coordinate is `y`, `x`, or `y`.
Here `fromDir ℓ` recovers `(x,y)` from those coordinates. This is the matrix
used in the direction hypotheses for the auxiliary polynomial of §3, so
that pulling the polynomial back along it gives a polynomial vanishing
appropriately in the first variable.
-/

section

namespace OAI.NumberTheory.ABC.Rational

variable {R : Type*} [Ring R]

/-- Inverse coordinate change: takes the chosen coordinates and returns
the standard coordinates. -/
def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem fromDir_rightInverse (ℓ : Fin 3) : ∃ d, fromDir (R := R) ℓ * d = 1 := by
  refine ⟨![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir, Matrix.one_fin_two]

/-- Index of the complementary coordinate in direction `ℓ`. -/
def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]

/-- Given three ring elements that don't necessarily satisfy the addition
relation, this is the correction that must be added to the `ℓ`th element
to get the correct first coordinate of the pair in direction `ℓ`. -/
def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0

variable {S T : Type*} [Ring S] [Ring T]

theorem fromDir_corrected (ℓ : Fin 3) (f : R →+* T) (g : S →+* T) (a : Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ) + g (discrepancy a ℓ), g (a (complementCoord ℓ))] =
      ![g (a 0), g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fromDir, complementCoord, discrepancy]

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.ResidualLemma
section

/-!
# Three polynomial representatives of one jet

The transfer step (§4.5) from an auxiliary polynomial as in §3
to `HasResidual`. We don't need positivity or smallness of ε here,
only that the jet length lost in translation is sufficiently small
relative to the allowance for reducing the multiplicity budget:
`s * ρ ≤ ε / 2`.
-/

section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing

/-- Given an auxiliary polynomial nonzero at the pair of values
at the target, produce the residuals `HasResidual`.
The three polynomials need only satisfy the addition relation at
the label points. The matrices `fromDir` are the three coordinate
changes used to pose the vanishing conditions on the auxiliary
polynomial in §3. -/
def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.Splitting
section

/-!
# From residuals to polynomial certificates

Interface for the arguments ending Section 4. Assume for each of the
three entries the existence of a representative for a common Witt
jet with prescribed factors, and residual degree/energy bounds. We
separate the ordinary Taylor coordinates, obtaining agreement on
product jets. Coefficient pairing then gives a polynomial certificate
for the integral probes upon reduction, as required in the finite
obstruction.

The bound on the degree of the certificate is relaxed here
to a factor `s^2` instead of `s+4`. The variable count can be as
large as `T`. Everything is over the prime field.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt

def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Assembly
section

/-!
# The finite-list reduction

Proves `Forbidden` from the following interfaces:
* `TargetLemma`, vanishing and the exclusion bound from §3;
* `ProbeLemma`, digit arguments and integral saving;
* `ResidualLemma`, the common Witt jet and three polynomial representatives;
* `SplitLemma`, including coefficient pairing with the probes;
* `IntegerObstruction`, which will come from §2's finite obstruction.

Thus all the algebraic constructions and the obstruction can be proved
separately from this file.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Vanishing OAI.NumberTheory.ABC.Witt Filter OAI.NumberTheory.Transcendence.PolyAction

namespace Param

variable {P : Param}

/-- From encodings and a ready prime to a certificate at one target. -/
private theorem certificate (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] {p : ℕ} [Fact p.Prime] (hp : P.E < p)
    {ι : Type} {t : ι → Triple} {z : ι → P.Axis → ℤ} {F : Form P.Axis P.E}
    (he : ∀ i, P.Encodes F (z i) (t i))
    {i₀ : ι} (hready : P.Ready (p := p) fromDir (t i₀))
    {T : ℕ} (hT : Fintype.card P.Axis ≤ T) (hm : P.s ^ 6 ∣ T) :
    HasCert
      (fun i j => (z i j : W p P.s (ZMod p)))
      (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
      0 i₀
      (P.scale.Cstar * (T * (p : ℝ) ^ (P.s - 1)))
      (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  obtain ⟨f, hf, hhit⟩ := hready T hm
  have hres : HasResidual p P.s F P.eps P.rho T z i₀ := by
    refine hr ?_ F hp ?_ hf ?_
    · exact P.rho_small.trans (by linarith [P.epos])
    · intro i
      simp only [(he i).eval_entry, ← Nat.cast_add]
      exact congrArg Nat.cast (t i).add
    · simp only [(he i₀).eval_entry, Int.cast_natCast]
      exact hhit
  refine hs hres ?_ P.rho_pos.le (P.rho_le.trans ?_) hT
  · exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  · linarith [P.ele]

/-- Seed for the obstruction from data on the selected list. -/
private def asSeed (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {F : Form P.Axis P.E}
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ} (he : ∀ i, P.Encodes F (z i) (t i)) :
    Seed P.scale where
  s := P.s
  s_lo := by exact_mod_cast ((by norm_num : (10 ^ 6 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  s_hi := le_rfl
  Axis := P.Axis
  Q := P.k ^ 3
  two_le_Q := by
    have hk : (2 : ℝ) ≤ P.k :=
      (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
    have hk' : 2 ≤ P.k := by exact_mod_cast hk
    exact (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk' _)
  power_two := by
    obtain ⟨l, hk⟩ := hP.2
    exact ⟨l * 3, by rw [hk, pow_mul]⟩
  card_le_Q := ha.trans (pow_le_pow_right₀ (by exact_mod_cast P.one_le_k) (by decide))
  n_mult := dvd_of_eq (pow_mul P.k 3 2).symm
  k := P.k
  k_lo := hP.1
  z := z
  H i := (t i).H
  H_ge_sq i := (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ 3)).trans (hb i).1
  H_ge_log i := calc
    _ ≤ (P.k : ℝ) * P.k ^ 2 := mul_le_mul_of_nonneg_left
      ((Real.log_le_self (by positivity)).trans (by exact_mod_cast ha)) (by positivity)
    _ = _ ^ 3 := (pow_succ' (P.k : ℝ) 2).symm
    _ ≤ _ := (hb i).1
  H_sep := hspace
  small i := (he i).small

private theorem selected_impossible
    (ho : IntegerObstruction) (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ}
    {F : Form P.Axis P.E}
    (hfit : ∀ T : ℕ, P.k ^ 2 ≤ T → P.Fits F T) (he : ∀ i, P.Encodes F (z i) (t i))
    (hfreq : ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      ∀ i, P.Ready (p := p) fromDir (t i)) :
    False := by
  have hmult : ∃ᶠ T : ℕ in atTop, P.s ^ 6 ∣ T :=
    frequently_atTop.mpr fun n =>
      ⟨P.s ^ 6 * n, Nat.le_mul_of_pos_left n (pow_pos (NeZero.pos _) _), dvd_mul_right ..⟩

  -- Use the obstruction with this seed, the probes `F.S`, and the
  -- certificates built from the simultaneous targets.
  apply ho P.scale (asSeed hP ha hb hspace he)
  refine ⟨P.k ^ 5, (hmult.and_eventually (eventually_ge_atTop (P.k ^ 2))).mono ?_⟩
  rintro T ⟨hm, hT⟩
  have hfit' := hfit T hT
  refine ⟨F.Row P.eps T (P.J T), Mon P.Axis (P.J T),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => F.S P.eps T (P.J T) (z i), hfit'.row, hfit'.col, ?_,
    fun i => (he i).good T hT, ?_⟩
  · have : (P.k : ℝ) ^ 5 ≤ P.scale.n := by
      change (P.k : ℝ) ^ 5 ≤ ((P.k ^ 6 : ℕ) : ℝ)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ P.one_le_k (by decide)
    exact hfit'.aspect.trans (add_le_add_left this _)
  · refine (hfreq.and_eventually (eventually_gt_atTop P.E)).mono ?_
    rintro p ⟨⟨hp, hready⟩, hpE⟩
    exact ⟨hp, fun i => certificate hr hs hpE he (hready i) (ha.trans hT) hm⟩

end Param

/-- Finite reduction (§4): from the obstruction, vanishing, and probe
interfaces to the bounds on exceptional lists. -/
theorem assemble (ho : IntegerObstruction) (htarget : TargetLemma)
    (hp : ProbeLemma) (hr : ResidualLemma) (hs : SplitLemma) :
    Forbidden := by
  intro P hP t hb hspace
  let : NeZero P.s := ⟨by exact_mod_cast P.s_pos.ne'⟩

  -- Encode each triple by a code of digit lengths and a tuple of small
  -- integers (base and digits).
  obtain ⟨ha, F, hfit, he⟩ := hp P
  choose code z henc using fun i => he (t i) (hb i)

  -- First take a sublist where `code` is constant as required to work
  -- with a single form. Then select simultaneous targets.
  have hlen : Fintype.card P.Code * (P.scale.N + P.exclusions) ≤ P.length := by
    unfold Param.Code Param.length
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm P.E 3, le_refl]
  obtain ⟨e, c, hcode⟩ := const_sublist code hlen
  obtain ⟨g, hfreq⟩ := P.selectTargets htarget
    (t := fun i => t (e i))
    (fun _ _ hij => hspace _ _ (e.strictMono hij))
    (fun _ _ => fromDir) (fun _ _ => fromDir_rightInverse)

  refine Param.selected_impossible ho hr hs hP ha
    (fun i => hb (e (g i)))
    (fun _ _ hij => hspace _ _ (e.strictMono (g.strictMono hij)))
    (z := fun i => z (e (g i)))
    (hfit c) (fun i => ?_) hfreq
  rw [← hcode (g i)]
  exact henc _

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesBounds
section

/-!
# Size bounds for forms

For each block, each row uses a product of factors and a monomial.
Its total degree budget is at most `(mu + 2) T`. This controls
archimedean size after translation to the label, provided the
original factors had reasonably small coefficient sums.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {E : ℕ} {ε : ℝ} {T J : ℕ}

lemma quota'_le (hε : 0 ≤ ε) (x : Fin E) :
    quota' ε T J x ≤ powIdx x * T := by
  refine (Nat.sub_le ..).trans (Nat.floor_le_of_le ?_)
  rw [Nat.cast_mul, mul_comm _ (T : ℝ)]
  gcongr
  have : 0 ≤ 2 * ε * powIdx x := by positivity
  linarith

variable {σ : Type} (F : Form σ E)

lemma k_le_mu (hε : 0 ≤ ε) (ℓ) : F.k ℓ ≤ F.mu ε ℓ := by
  have hk : (F.k ℓ : ℝ) ≤ F.K := Nat.cast_le.mpr (F.k_le ℓ)
  unfold Form.mu
  split
  · subst ℓ
    have := mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 1 / 2 + ε by positivity)
    linarith
  · exact hk

lemma mu_le (hε : ε ≤ 1 / 2) (ℓ) : F.mu ε ℓ ≤ F.K := by
  unfold Form.mu
  split
  · exact sub_le_self _ (mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (F.k_le 0))) (sub_nonneg.mpr hε))
  · rfl

lemma budget (hε : 0 ≤ ε) (hT : 0 < T) (ℓ) :
    (F.degH ε T J ℓ : ℝ) + F.L ε T J ℓ ≤
      (F.mu ε ℓ + 2) * T := by
  have hd : F.degH ε T J ℓ ≤ F.k ℓ * T := by
    unfold Form.degH Form.k
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [mul_right_comm (powIdx x)]
    exact Nat.mul_le_mul_right _ (quota'_le hε x)
  have hd' : (F.degH ε T J ℓ : ℝ) ≤ F.mu ε ℓ * T := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (k_le_mu F hε _) (by positivity)
  unfold Form.L
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hd'),
    (Nat.one_le_cast (α := ℝ)).mpr hT]

lemma degree_h (ℓ) :
    (F.h ε T J ℓ).totalDegree ≤ F.degH ε T J ℓ := by
  refine (totalDegree_finsetProd ..).trans ?_
  exact Finset.sum_le_sum (fun x _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (F.deg ℓ x)))

lemma norm_h (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) :
    ‖F.h ε T J ℓ‖ ≤ exp (F.degH ε T J ℓ) := by
  unfold Form.degH
  rw [Nat.cast_sum, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (by intros; positivity) ?_)
  intro x _
  rw [Nat.cast_mul, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (hg x) _)

private lemma norm_translate {w d : ℝ} {z : σ → ℤ} (hw : 0 ≤ w)
    (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (P : MvPolynomial σ ℤ) (hn : ‖P‖ ≤ exp d) (hd : P.totalDegree ≤ d) :
    ‖translate z P‖ ≤ exp ((w + 3) * d) := by
  -- Translation costs exp(w + 2) per degree in coefficient 1-norm.
  have hX (i : σ) : ‖C (z i) + X i‖ ≤ exp (w + 2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_C, Int.norm_eq_abs, norm_X, exp_add]
    linarith only [hz i, one_le_exp hw,
      mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos w).le]
  refine (norm_bind₁_le_pow (one_le_exp (by positivity)) hX P).trans ?_
  rw [← exp_nat_mul, show (w + 3) * d = d + d * (w + 2) by ring, exp_add]
  gcongr

/-- The raw archimedean bound per block. -/
lemma abs_S_le (hε : 0 ≤ ε) (hT : 0 < T)
    {w : ℝ} {z : σ → ℤ} (hw : 0 ≤ w) (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) (r c) :
    |(F.S ε T J z ℓ r c : ℝ)| ≤
      exp (((w + 3) * (F.mu ε ℓ + 2)) * T) := by
  rcases r with ⟨ℓ', m⟩
  rw [← Int.norm_eq_abs, Form.S_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change ℓ' = ℓ at h
    subst ℓ'
    rw [mul_assoc (w + 3)]
    have hb := budget (J := J) F hε hT ℓ
    refine (norm_coeff_le ..).trans (norm_translate hw hz _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      exact (norm_h F ℓ hg).trans (exp_le_exp.mpr
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb))
    · refine le_trans ?_ hb
      rw [← Nat.cast_add, Nat.cast_le]
      exact (totalDegree_mul ..).trans (add_le_add (degree_h F ℓ)
        ((totalDegree_monomial_le ..).trans m.le))

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.Split
section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt MvPolynomial Split

variable {σ : Type} {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem encoded_prod [Fintype σ] {K τ : Type} [Field K] [CharP K p] [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {J : ℕ} {d M E wd : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd) :
    let b' (e : τ) := b e - 2 * J
    let H : ℕ := ∑ e, b' e * n e
    Encoded p d J (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk

private theorem evalU_eq (q : MvPolynomial σ ℤ) :
    evalU p s q =
      aeval (basePow p s) (map (Int.castRingHom (ZMod p)) q) := by
  rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    show (algebraMap _ _).comp _ = Int.castRingHom _ from Subsingleton.elim ..]
  rfl

variable {ι : Type} {E T : ℕ} {F : Form σ E} {ε ρ : ℝ}
  {z : ι → σ → ℤ} {iStar : ι}

/-- The low degree factors after separation. -/
private theorem factors [Fintype σ]
    (res : HasResidual p s F ε ρ T z iStar)
    (hρ : ρ ≤ 1) (hf : Fintype.card σ ≤ T) :
    let J := ⌊ρ * T⌋₊
    let D := T * P p s
    let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
    ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B : Mixed σ s (ZMod p),
        WittDeg p ((s + 2) * D) B ∧
        B.totalDegree + J ≤ F.L ε T J ℓ ∧
        ∀ i, Rect (zw i) (ρ * D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε T J ℓ)) * B))
          (C Φ) := by
  intro J D zw
  have hp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * (2 * J) ≤
      (s + 2) * D := by
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ, hΦ, hall⟩ := res
  refine ⟨Φ, hΦ, fun ℓ => ?_⟩
  obtain ⟨R, hM, hE, hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e : Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B, hW, ht, hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B, hW, Nat.add_le_add ht hJ, fun i => ?_⟩
  conv => enter [4, 2, 1, 2]; simp only [Form.h, map_prod, map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm

private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) ((translate u (h * monomial I 1)).coeff m)) =
      (ordShift x (ordinary h') * ordShift x (monomial I 1)).coeff m := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]

private theorem degree_slack {n D ρ : ℝ} (hn : 3 ≤ n) (hρ : ρ ≤ 1) (hD : 0 ≤ D) :
    (n + 2) * D + ρ * D ≤ n^2 * D := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD

/-- From the residual condition to polynomial certificates for
the reductions of the integer probes. -/
theorem splitLemma : SplitLemma := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res hs _ hρ hf J D
  obtain ⟨Φ, hΦ, hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply, Form.S_apply]
    by_cases h : t = ℓ
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i ℓ
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · exact degree_slack (by exact_mod_cast hs) hρ
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)

end OAI.NumberTheory.ABC.Rational

end
