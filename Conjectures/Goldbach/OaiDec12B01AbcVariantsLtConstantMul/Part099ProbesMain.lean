import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part090Split

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Rational.ProbesGrouping
section

/-!
# Grouping factors by exponent

For an integer entry we need a factorization whose exponents are
between 1 and E, with the sum of logs of the bases paid for roughly
by log rad(entry). We first prove the multiplicative lemma in a form
that can equally be applied e.g. to ideals.

See §4.2 of the manuscript.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open Finset

variable {E : ℕ}

/-- Split a multiplicity into groups. Think of m x as the
number of copies to be put in group x (for exponent x + 1). -/
private lemma split_mult (hE : 0 < E) (k : ℕ) :
    ∃ m : Fin E → ℕ, ∑ x, m x * powIdx x = k ∧
      (∑ x, m x) * E ≤ E + k := by
  cases k with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k =>
    -- q full groups, one group of size 1 + k % E
    let q := k / E
    let L : Fin E := ⟨E - 1, Nat.sub_lt hE Nat.one_pos⟩
    let r : Fin E := ⟨k % E, k.mod_lt hE⟩
    have hL : powIdx L = E := Nat.sub_add_cancel hE
    refine ⟨fun x => (if x = L then q else 0) + (if x = r then 1 else 0), ?_, ?_⟩
    · simp [add_mul, ite_mul, sum_add_distrib, hL]
      change q * E + (k % E + 1) = k + 1
      rw [mul_comm q, ← add_assoc, Nat.div_add_mod]
    · simp [sum_add_distrib, add_mul]
      have : q * E ≤ k := k.div_mul_le_self E
      omega

/-- Repackage a product of possibly large powers into bounded powers.
The product of the resulting bases, raised to E, divides the original
product times the E-th power of the product of the original bases.
In particular, grouping prime powers this way gives the estimate on
cost in terms of the radical. -/
lemma group_powers {M ι : Type*} [CommMonoid M]
    (hE : 0 < E) (s : Finset ι) (p : ι → M) (k : ι → ℕ) :
    ∃ g : Fin E → M,
      ∏ x, g x ^ powIdx x = ∏ i ∈ s, p i ^ k i ∧
      (∏ x, g x) ^ E ∣ (∏ i ∈ s, p i) ^ E * ∏ i ∈ s, p i ^ k i := by
  choose m hm bm using fun i => split_mult hE (k i)
  refine ⟨fun x => ∏ i ∈ s, p i ^ m i x, ?_, ?_⟩
  · simp_rw [← prod_pow, ← pow_mul]
    rw [prod_comm]
    simp_rw [prod_pow_eq_pow_sum, hm]
  · rw [prod_comm, ← prod_pow s, ← prod_pow s, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
    rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (bm i)

open Real (log)

lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)

lemma log_radical_mul {m n : ℕ} (h : m.Coprime n) :
    log (radical (m * n)) = log (radical m) + log (radical n) := by
  unfold radical
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr (radical_pos m).ne')
    (Nat.cast_ne_zero.mpr (radical_pos n).ne')

/-- Bounded-exponent factorization with controlled cost. -/
structure Factors (E n : ℕ) where
  g : Fin E → ℕ
  pos : ∀ x, 0 < g x
  prod_pow : ∏ x, g x ^ powIdx x = n
  overhead : ∑ x, log (g x) ≤ log (radical n) + log n / E

lemma exists_factors (hE : 0 < E) {n : ℕ} (hn : 0 < n) :
    Nonempty (Factors E n) := by
  obtain ⟨g, hg, hd⟩ := group_powers hE n.primeFactors id n.factorization
  dsimp only [id_eq] at hg hd
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hg hd
  have hp (x) : 0 < g x := by
    have h := prod_ne_zero_iff.mp (hg.symm ▸ hn.ne' :
      ∏ x, g x ^ powIdx x ≠ 0) x (mem_univ x)
    exact Nat.pos_of_ne_zero ((pow_ne_zero_iff (powIdx_pos x).ne').mp h)
  refine ⟨⟨g, hp, hg, ?_⟩⟩
  have hrad := radical_pos n
  have hd' := Nat.le_of_dvd (by positivity : 0 < radical n ^ E * n) hd
  have hp' : 0 < (∏ x, g x) ^ E := pow_pos (prod_pos (fun x _ => hp x)) _
  have hl := Real.log_le_log (Nat.cast_pos.mpr hp') (Nat.cast_le.mpr hd')
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (hp x).ne')] at hl
  rw [← sub_le_iff_le_add', le_div_iff₀' (Nat.cast_pos.mpr hE), mul_sub]
  exact sub_le_iff_le_add'.mpr hl

namespace Factors

variable {n : ℕ} (G : Factors E n)

lemma log_nonneg (x : Fin E) : 0 ≤ log (G.g x) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (G.pos x))

lemma log_prod (v : Fin E → ℕ) :
    log ((∏ x, G.g x ^ v x : ℕ) : ℝ) = ∑ x, v x * log (G.g x) := by
  push_cast
  have h x : (G.g x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos x).ne'
  rw [Real.log_prod (fun x _ => pow_ne_zero _ (h x))]
  simp_rw [Real.log_pow]

lemma sum_log : ∑ x, powIdx x * log (G.g x) = log n := by
  rw [← log_prod, G.prod_pow]

lemma log_le (x : Fin E) : log (G.g x) ≤ log n := by
  rw [← G.sum_log]
  exact (le_mul_of_one_le_left (G.log_nonneg x)
      (Nat.one_le_cast.mpr (powIdx_pos x))).trans
    (single_le_sum (f := fun y => powIdx y * log (G.g y))
      (fun y _ => mul_nonneg (by positivity) (G.log_nonneg y)) (mem_univ x))

end Factors

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesDigits
section

/-!
# Digit polynomials

A nonnegative integer below exp(n h) can be recovered by an integer
polynomial of degree budget n on inputs of size at most exp(h) + 1,
using distinct coordinates for the base and digits respectively,
with base ⌈exp h⌉ and n digits. The same polynomial works for all h
and all such integers, and its coefficient 1-norm is at most n.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Digits

open MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*} {n : ℕ}

/-- Read a number from base and digit coordinates, units digit first. -/
def poly (b : σ) (d : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ j, X (d j) * X b ^ j.val

lemma degree (b : σ) (d : Fin n → σ) :
    (poly b d).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans
    ((add_le_add le_rfl (totalDegree_pow ..)).trans ?_)
  rw [totalDegree_X, totalDegree_X, mul_one, add_comm]
  exact j.isLt

lemma norm_le (b : σ) (d : Fin n → σ) :
    ‖poly b d‖ ≤ n := by
  refine (norm_sum_le_of_le _ (n := fun _ => 1) ?_).trans (by simp)
  intro j _
  exact (norm_mul_le ..).trans (by
    rw [norm_X, one_mul]
    exact (norm_pow_le ..).trans (by simp))

def base (h : ℝ) : ℕ := ⌈exp h⌉₊

lemma base_le (h : ℝ) : (base h : ℝ) ≤ exp h + 1 :=
  (Nat.ceil_lt_add_one (exp_pos h).le).le

/-- Set the digits to recover a prescribed natural number below the limit,
given that the point has the specified base and digit coordinates. -/
lemma write (b : σ) (d : Fin n → σ) {h : ℝ} {m : ℕ}
    (hm : m < exp (n * h)) :
    ∃ c : Fin n → Fin (base h), ∀ z : σ → ℤ,
      z b = base h → (∀ j, z (d j) = (c j).val) → eval z (poly b d) = m := by
  have hm' : m < base h ^ n := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine hm.trans_le ?_
    rw [exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (exp_pos h).le (Nat.le_ceil _) _
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨m, hm'⟩ : Fin (base h ^ n))
  have hc' := congr_arg Fin.val hc
  rw [finFunctionFinEquiv_apply] at hc'
  refine ⟨c, fun z hb hd => ?_⟩
  simp only [poly, map_sum, map_mul, map_pow, eval_X, hb, hd]
  exact_mod_cast hc'

end Digits

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesCodes
section

/-!
# Polynomial forms determined by the codes

The code specifies the number of digits for each factor. This alone
determines our polynomials. For the coarse degree bound we don't even
need that the code actually comes from some triple.

Here we also collect a few numerical facts about the parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

variable (P : Param)

lemma ten_le_k : 10 ≤ (P.k : ℝ) :=
  (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)

lemma k_pos : 0 < (P.k : ℝ) := zero_lt_one.trans_le P.one_le_k

lemma eps_le_half : P.eps ≤ 1 / 2 := P.ele.trans (by norm_num)

lemma s_cube_le : (P.s : ℝ) ^ 3 ≤ P.k :=
  (pow_le_pow_right₀ P.one_le_s (by decide : 3 ≤ (10 : ℕ))).trans P.klim

lemma headroom : 100 * (P.s : ℝ) ^ 2 ≤ P.eps * P.k := by
  have hp := P.epos
  linear_combination (P.s : ℝ) ^ 2 * ((by norm_num : (100 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
    + P.eps * s_cube_le P

lemma hundred_le_eps_mul_k : 100 ≤ P.eps * P.k :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ P.one_le_s)).trans (headroom P)

lemma k_le_T {T : ℕ} (h : P.k ^ 2 ≤ T) : P.k ≤ T :=
  (Nat.le_self_pow (by decide) P.k).trans h

lemma T_pos {T : ℕ} (h : P.k ^ 2 ≤ T) : 0 < T :=
  (Nat.cast_pos.mp (k_pos P)).trans_le (k_le_T P h)

lemma rough_product : 3 * (P.s ^ 2 * (P.k + 1)) + 3 ≤ P.k ^ 2 := by
  have h : 100 * (P.s : ℝ) ^ 2 ≤ P.k :=
    (headroom P).trans (mul_le_of_le_one_left (by positivity) ((eps_le_half P).trans (by norm_num)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ 3 * ((P.k / 100 : ℝ) * (2 * P.k)) + 3 := by
      gcongr
      · exact (le_div_iff₀' (by norm_num)).mpr h
      · linarith only [P.one_le_k]
    _ ≤ _ := by nlinarith only [ten_le_k P, sq_nonneg ((P.k : ℝ) - 10)]

lemma sum_powIdx : ∑ x : Fin P.E, powIdx x ≤ P.s ^ 2 := by
  calc
    _ ≤ ∑ _x : Fin P.E, P.s :=
      Finset.sum_le_sum (fun x _ => (powIdx_le x).trans P.E_le)
    _ = P.E * P.s := by simp
    _ ≤ P.s ^ 2 := by rw [sq]; gcongr; exact P.E_le

lemma axis_le : Fintype.card P.Axis ≤ P.k ^ 2 := by
  simp only [Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  refine le_trans ?_ (rough_product P)
  gcongr
  · exact P.E_le.trans (Nat.le_self_pow (by decide) _)
  · norm_num

variable {P} (c : P.Code)

/-- Number of digits assigned to a factor. -/
def len (ℓ : Fin 3) (x : Fin P.E) : ℕ :=
  (c ℓ x).val + 1

lemma len_le (ℓ) (x) : len c ℓ x ≤ P.k + 1 := (c ℓ x).isLt

/-- Coordinate for each of its digits (`none` is used for the base). -/
def coord (ℓ) (x) (j : Fin (len c ℓ x)) : P.Axis :=
  some (ℓ, x, Fin.castLE (len_le c ℓ x) j)

/-- The form for this code. -/
def digitForm : Form P.Axis P.E where
  g ℓ x := Digits.poly none (coord c ℓ x)
  n := len c
  K := Finset.univ.sup' Finset.univ_nonempty (fun ℓ => ∑ x, powIdx x * len c ℓ x)
  deg _ _ := Digits.degree _ _
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * len c i x) (Finset.mem_univ ℓ)

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma norm_g (ℓ) (x) :
    ‖(digitForm c).g ℓ x‖ ≤ Real.exp ((digitForm c).n ℓ x) :=
  (Digits.norm_le _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma K_eq : ∃ ℓ, (digitForm c).K = (digitForm c).k ℓ := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ((digitForm c).k)
  exact ⟨ℓ, h⟩

lemma K_rough : (digitForm c).K + 3 ≤ P.k ^ 2 := by
  obtain ⟨ℓ, he⟩ := K_eq c
  rw [he]
  refine le_trans (Nat.add_le_add_right ?_ 3) (rough_product P)
  calc
    _ ≤ ∑ x : Fin P.E, powIdx x * (P.k + 1) :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (len_le c ℓ x))
    _ ≤ P.s ^ 2 * (P.k + 1) := by rw [← Finset.sum_mul]; gcongr; exact sum_powIdx P
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesRecord
section

/-!
# Encoding an abc triple

Factor the three entries; choose digit counts from the logs of the
resulting factors (at most one overhead digit past the real-valued
target for each); then recover the entries by evaluating at base and
digit coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable (P : Param) (t : Triple)

lemma E_pos : 0 < P.E :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) P.epos)

lemma entry_pos (ℓ) : 0 < t.val ℓ := by
  fin_cases ℓ
  · exact t.apos
  · exact t.bpos
  · exact t.cpos

lemma entry_le (ℓ) : log (t.val ℓ) ≤ t.H := by
  apply log_le_log (Nat.cast_pos.mpr (entry_pos t ℓ)) (Nat.cast_le.mpr _)
  fin_cases ℓ
  · exact t.ab.trans t.bc.le
  · exact t.bc.le
  · exact le_rfl

/-- Height budget per digit, before small additive losses. -/
def step : ℝ := t.H / P.k

lemma step_pos : 0 < step P t := div_pos t.H_pos (k_pos P)
lemma k_step : P.k * step P t = t.H := mul_div_cancel₀ _ (k_pos P).ne'

/-- Data of factors and a code-point pair encoding them cost-efficiently. -/
structure Record where
  c : P.Code
  z : P.Axis → ℤ
  factor : ∀ ℓ, Factors P.E (t.val ℓ)
  eval_g : ∀ ℓ x, eval z ((digitForm c).g ℓ x) = (factor ℓ).g x
  z_bound : ∀ i, |(z i : ℝ)| ≤ exp (step P t) + 1
  cost : ∀ ℓ x,
    (digitForm c).n ℓ x * step P t ≤ log ((factor ℓ).g x) + step P t

private lemma choose_count {g : ℕ} (gp : 0 < g) (gle : log g ≤ t.H) :
    ∃ i : Fin (P.k + 1),
      (↑(i.val + 1) : ℝ) * step P t ≤ log g + step P t ∧
      g < exp ((↑(i.val + 1) : ℝ) * step P t) := by
  have hs := step_pos P t
  have hlog : 0 ≤ log g := log_nonneg (Nat.one_le_cast.mpr gp)
  let q := log g / step P t
  have hq : q ≤ P.k := (div_le_iff₀ hs).mpr ((k_step P t).symm ▸ gle)
  refine ⟨⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hq)⟩, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hlog hs.le))) le_rfl
  · rw [← log_lt_iff_lt_exp (Nat.cast_pos.mpr gp), ← div_lt_iff₀ hs, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one q

lemma exists_record : Nonempty (Record P t) := by
  let G (ℓ) := Classical.choice (exists_factors (E_pos P) (entry_pos t ℓ))
  choose c low high using fun ℓ x =>
    choose_count P t ((G ℓ).pos x) (((G ℓ).log_le x).trans (entry_le t ℓ))
  change P.Code at c
  choose d hd using fun ℓ x => Digits.write none (coord c ℓ x) (high ℓ x)
  let b := Digits.base (step P t)
  -- Base and digits, padded with zeros
  let z : P.Axis → ℤ
    | none => b
    | some (ℓ, x, j) =>
      if h : j.val < len c ℓ x then (d ℓ x ⟨j.val, h⟩).val else 0
  refine ⟨⟨c, z, G, ?_, ?_, low⟩⟩
  · intro ℓ x
    apply hd ℓ x z rfl
    intro j
    simp [coord, z]
  · rintro (_ | ⟨ℓ, x, j⟩)
    · simpa [z, b] using Digits.base_le (step P t)
    · dsimp [z]
      split
      next h =>
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr (d ℓ x ⟨j.val, h⟩).isLt.le).trans (Digits.base_le _)
      next =>
        simp only [Int.cast_zero, abs_zero]
        positivity

lemma step_big (bad : P.Bad t) : P.k ≤ step P t := by
  apply (le_div_iff₀ (k_pos P)).mpr
  rw [← sq]
  exact (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ (3 : ℕ))).trans bad.1

lemma eps_step (bad : P.Bad t) : 100 ≤ P.eps * step P t :=
  (hundred_le_eps_mul_k P).trans (mul_le_mul_of_nonneg_left (step_big P t bad) P.epos.le)

lemma step_le : step P t ≤ t.H := by
  conv_rhs => rw [← k_step P t]
  exact le_mul_of_one_le_left (step_pos P t).le P.one_le_k

namespace Record
variable {P t} (r : Record P t)

lemma small (bad : P.Bad t) (i) :
    |(r.z i : ℝ)| ≤ exp (2 * t.H / P.k) := by
  have hs : 1 ≤ step P t := P.one_le_k.trans (step_big P t bad)
  have he : 2 ≤ exp (step P t) := by linarith only [hs, add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc, ← step, two_mul, exp_add]
  nlinarith only [he]

lemma eval_entry (ℓ) : eval r.z ((digitForm r.c).a ℓ) = t.val ℓ := by
  conv_rhs => rw [← (r.factor ℓ).prod_pow]
  simp only [Form.a, map_prod, map_pow, r.eval_g, Nat.cast_prod, Nat.cast_pow]

end Record

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesArch
section

/-!
# Archimedean estimate

The coarse archimedean estimate holds for every block.
For the first block the degree budget gives a sharper cost;
we use this when actually extracting a saving.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Record
open Real

variable {P : Param} {t : Triple} (r : Record P t)

/-- Total digit cost, including up to one overhead digit per factor. -/
private lemma cost_entry (ℓ) :
    ((digitForm r.c).k ℓ : ℝ) * step P t ≤ log (t.val ℓ) + P.eps * t.H := by
  calc
    _ ≤ ∑ x, powIdx x * (log ((r.factor ℓ).g x) + step P t) := by
      rw [Form.k, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.cost ℓ x) (by positivity)
    _ ≤ _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, (r.factor ℓ).sum_log, ← Finset.sum_mul]
      conv_rhs => rw [← k_step P t, ← mul_assoc]
      have hs : (∑ x : Fin P.E, (powIdx x : ℝ)) ≤ (P.s : ℝ) ^ 2 := by
        exact_mod_cast sum_powIdx P
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((hs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))).trans (headroom P))
        (step_pos P t).le)

private lemma cost_global :
    ((digitForm r.c).K : ℝ) * step P t ≤ t.H + P.eps * t.H := by
  obtain ⟨ℓ, he⟩ := K_eq r.c
  rw [he]
  exact (r.cost_entry ℓ).trans (add_le_add (entry_le t ℓ) le_rfl)

private lemma cost_all (ℓ) :
    (digitForm r.c).mu P.eps ℓ * step P t ≤ t.H + P.eps * t.H :=
  (mul_le_mul_of_nonneg_right (mu_le _ (eps_le_half P) ℓ) (step_pos P t).le).trans r.cost_global

private lemma cost_first :
    (digitForm r.c).mu P.eps 0 * step P t ≤
      (t.H + log t.a) / 2 + 2 * P.eps * t.H := by
  -- Allocate 1 / 2 − ε to the first entry and use the global bound for the rest.
  have ha := r.cost_entry 0
  change _ ≤ log t.a + _ at ha
  have hp := P.epos
  have hp' : 0 ≤ 1 / 2 - P.eps := sub_nonneg.mpr (eps_le_half P)
  rw [Form.mu, ite_eq_left rfl]
  linear_combination
    (1 / 2 + P.eps) * r.cost_global + (1 / 2 - P.eps) * ha +
    P.eps * Real.log_nonneg (Nat.one_le_cast.mpr t.apos)

/-- Paying also for coefficient masses, translation, and an extra
two degrees per unit T. -/
private lemma pay_errors (bad : P.Bad t) (ℓ) :
    (step P t + 3) * ((digitForm r.c).mu P.eps ℓ + 2) ≤
      (digitForm r.c).mu P.eps ℓ * step P t + 3 * P.eps * t.H := by
  have hp := P.epos
  have h₁ : 2 * step P t ≤ P.eps * t.H := by
    conv_rhs => rw [← k_step P t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_eps_mul_k P))
      (step_pos P t).le
  have h₂ : 6 ≤ P.eps * t.H :=
    ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)).trans
      (mul_le_mul_of_nonneg_left (step_le P t) hp.le)
  have h₃ : 3 * (digitForm r.c).mu P.eps ℓ ≤ P.eps * t.H := by
    have hm := (Nat.cast_nonneg _).trans (k_le_mu (digitForm r.c) hp.le ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps / 2 * r.cost_all ℓ +
      (digitForm r.c).mu P.eps ℓ / 2 * ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)) +
      P.eps * t.H / 2 * ((eps_le_half P).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linear_combination h₁ + h₂ + h₃

lemma arch_all (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (ℓ i j) :
    |((digitForm r.c).S P.eps T J r.z ℓ i j : ℝ)| ≤ exp (3 * (T * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad ℓ).trans ?_) (by positivity)
  have hH := t.H_pos
  linear_combination r.cost_all ℓ + 4 * t.H * eps_le_half P

lemma arch_first (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (i j) :
    |((digitForm r.c).S P.eps T J r.z 0 i j : ℝ)| ≤
      exp (T * ((t.H + log t.a) / 2 + 5 * P.eps * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad 0).trans ?_) (by positivity)
  linear_combination r.cost_first

end Record

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesDivisor
section

/-!
# Integer divisors by block

In each probe block the entries are Taylor coefficients up to order J
of products with given powers of each factor. Taking coefficients costs
at most J copies of each factor for divisibility, leaving an explicit
common integer divisor. We estimate this divisor in terms of the multiplicity
budgets and the radical, as in §4.3.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable {E : ℕ}

/-- Undifferentiated copies left for one exponent. -/
def remain (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota' ε T J x - J

variable {ε : ℝ} {T J : ℕ}

lemma remain_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T) (x : Fin E) :
    T * (((1 / 2) - 3 * ε) * powIdx x - (1 / 2)) ≤ remain ε T J x := by
  have hu : (quota ε T x : ℝ) ≤ (remain ε T J x : ℝ) + 3 * J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota ε T x ≤ remain ε T J x + 3 * J)
  unfold quota at hu
  linear_combination hu + hJ + ε * T * ((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
    + (Nat.lt_floor_add_one ((T : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x))).le

namespace Factors
variable {n : ℕ} (G : Factors E n)

/-- Common divisor for the probe block built on these factors. -/
def divisor (ε : ℝ) (T J : ℕ) : ℕ :=
  ∏ x, G.g x ^ remain ε T J x

lemma divisor_pos : 0 < G.divisor ε T J :=
  Finset.prod_pos (fun x _ => pow_pos (G.pos x) _)

/-- In particular, a coprime pair of entries has coprime divisors. -/
lemma divisor_dvd_pow (hε : 0 ≤ ε) :
    G.divisor ε T J ∣ n ^ T := by
  conv_rhs => rw [← G.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro x _
  rw [← pow_mul]
  exact pow_dvd_pow _ ((Nat.sub_le ..).trans (quota'_le hε x))

lemma divisor_dvd_probe {σ : Type} (F : Form σ E)
    (z : σ → ℤ) (ℓ) (hg : ∀ x, eval z (F.g ℓ x) = G.g x) (r c) :
    (G.divisor ε T J : ℤ) ∣ F.S ε T J z ℓ r c := by
  rw [Form.S_apply]
  split
  case isFalse => exact dvd_zero _
  unfold Form.h divisor remain
  rw [coeff_translate, Nat.cast_prod]
  simp_rw [Nat.cast_pow, ← hg, ← map_pow, ← map_prod]
  exact map_dvd _ (Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)

/-- Log size recovered by divisibility in one block. The loss is small
per unit of the entry's log size (including for entry 1, with no loss). -/
lemma log_divisor_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ 2 * ε) :
    T * ((log n - log (radical n)) / 2 - 4 * ε * log n)
      ≤ log (G.divisor ε T J) := by
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (2 * ε) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (Nat.one_le_cast.mpr hn))))
  calc
    _ ≤ T * ((1 / 2 - 3 * ε) * log n - 1 / 2 * ∑ x, log (G.g x)) := by
      linear_combination (T : ℝ) / 2 * hover
    _ = ∑ x, (T * ((1 / 2 - 3 * ε) * powIdx x - 1 / 2)) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [divisor, G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remain_lb hε hJ x) (G.log_nonneg x))

end Factors

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesDimensions
section

/-!
# Probe dimensions

Monomials of bounded total degree on the axes index the rows in
one block, and similarly the columns. This gives a polynomial growth
bound in T, and (using a ratio of binomial coefficients) an aspect
bound independent of T. Blocks have a uniform bound on degree / T
over all the codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

private lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)

/-- Compare dimensions by a ratio of (degree + 1), via termwise
comparison in the binomial coefficient formulas. -/
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    card (Mon σ a) ≤ k ^ card σ * card (Mon σ b) := by
  refine Nat.le_of_mul_le_mul_left ?_ (card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _

variable (P : Param)

private lemma J_lo (T : ℕ) : T ≤ P.k * (P.J T + 1) := by
  have h := (Nat.lt_floor_add_one (P.rho * T)).le
  change 1 / (P.s : ℝ) ^ 3 * T ≤ (P.J T : ℝ) + 1 at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos P.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (s_cube_le P) (by positivity))

private lemma J_hi (T : ℕ) : P.J T ≤ T := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [P.rho_le, P.ele]

private lemma k_bound : 10 ≤ P.k := by exact_mod_cast ten_le_k P

private lemma axis_margin : 1 + 3 * card P.Axis + 2 * card P.Axis ≤ P.k ^ 3 := by
  rw [pow_succ]
  have := k_bound P
  have sq : 1 ≤ P.k ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [sq, axis_le P, Nat.mul_le_mul_left (P.k ^ 2) (k_bound P)]

variable {P} (c : P.Code) {T : ℕ}

private lemma L_hi (hT : P.k ^ 2 ≤ T) (ℓ) :
    (digitForm c).L P.eps T (P.J T) ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := budget (J := P.J T) (digitForm c) P.epos.le (T_pos P hT) ℓ
  calc
    _ ≤ ((digitForm c).mu P.eps ℓ + 3) * T := by
      linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) ((digitForm c).degH P.eps T (P.J T) ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le (digitForm c) (eps_le_half P) ℓ) _).trans
        (by exact_mod_cast K_rough c)

private lemma ratio (hT : P.k ^ 2 ≤ T) :
    card ((digitForm c).Row P.eps T (P.J T)) ≤
      P.k ^ (1 + 3 * card P.Axis) * card (Mon P.Axis (P.J T)) := by
  rw [Fintype.card_sigma]
  have hk := k_bound P
  calc
    _ ≤ ∑ _ : Fin 3,
          (P.k ^ 3) ^ (card P.Axis) * card (Mon P.Axis (P.J T)) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ, mul_assoc]
      exact (L_hi c hT ℓ).trans (Nat.mul_le_mul_left _ (J_lo P T))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_add, pow_one, pow_mul, mul_assoc P.k]
      gcongr
      omega

open Real

lemma fits (hT : P.k ^ 2 ≤ T) : P.Fits (digitForm c) T := by
  have hk := k_bound P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hd := axis_margin P
  have he : P.k ^ 3 ≤ P.k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col : card (Mon P.Axis (P.J T)) ≤ T ^ (2 * card P.Axis) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have : 2 ≤ T := by omega
    nlinarith only [this, J_hi P T]
  have rat := ratio c hT
  constructor
  · apply rat.trans
    calc
      _ ≤ T ^ (1 + 3 * card P.Axis) * T ^ (2 * card P.Axis) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'), log_pow]
    gcongr
    calc
      _ ≤ (1 + 3 * card P.Axis : ℕ) * (P.k : ℝ) := by
        gcongr; exact log_le_self hk'.le
      _ ≤ _ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesMain
section

/-!
# Saving and proof of the probe lemma

Putting together §§4.2–3: the three blocks gain at disjoint prime
sets. Their log divisibility gains outweigh even the cost at infinity
of the first block, with the first entry cancelling out — regardless
of how close it might be to one.

Guide to implementation of the probe lemma:

* `Grouping`: bounded-exponent factorization
* `Digits`: writing naturals in a base, and recovering by a polynomial
* `Bounds`: generic archimedean bounds via coefficient 1-norm
* `Divisor`: generic divisibility bounds
* `Codes`: the forms from digit counts
* `Dimensions`: growth in T, and aspect bound independent of T
* `Record`: encoding by a point
* `Arch`: specialized archimedean bounds, including first-block improvement
* Here: cancellation estimate and assembly

As compared with the paper, we pad the digit lists to use axes
of a fixed shape. Also our number of actual digits used per factor
can be slightly larger than the paper's (divide log size by H/k
rather than log base before flooring; still within budget).
Constants are conservative; we use the same formulas for divisibility
powers, with our parameters.
See the code and comments in `Base` for parameter conventions.
Full column rank isn't part of the probe lemma (certification by the
polynomial matrix later gives the necessary rank).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Real Probes

variable (t : Triple)

private lemma entries_pairwise :
    Pairwise (fun i j => (t.val i).Coprime (t.val j)) := by
  have hac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact t.cop
  · exact hac
  · exact t.cop.symm
  · exact (h rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (h rfl).elim

private lemma sum_log_rad : ∑ ℓ, log (radical (t.val ℓ)) = t.R := by
  have habc : (t.a * t.b).Coprime t.c :=
    (entries_pairwise t (by decide : (0 : Fin 3) ≠ 2)).mul_left
      (entries_pairwise t (by decide : (1 : Fin 3) ≠ 2))
  rw [Fin.sum_univ_three, Triple.R, log_radical_mul habc, log_radical_mul t.cop]
  rfl

variable {t} {P : Param}

private lemma second_large (bad : P.Bad t) : t.H ≤ log t.b + P.eps * t.H := by
  calc
    _ ≤ log (t.b * 2) := by
      have hab : t.c ≤ t.b * 2 := by rw [← t.add, mul_two]; gcongr; exact t.ab
      exact log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast hab)
    _ = log t.b + log 2 := log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)
    _ ≤ _ := by
      have h : 100 ≤ P.eps * t.H :=
        (eps_step P t bad).trans (mul_le_mul_of_nonneg_left (step_le P t) P.epos.le)
      exact add_le_add le_rfl
        ((log_le_self (by norm_num : (0 : ℝ) ≤ 2)).trans ((by norm_num : (2 : ℝ) ≤ 100).trans h))

/-- The log of the first entry cancels. -/
private lemma gain (bad : P.Bad t) :
    (t.H + log t.a) / 2 + 5 * P.eps * t.H + 1 / P.s * t.H ≤
      ((∑ ℓ, log (t.val ℓ)) - t.R) / 2 - 12 * P.eps * t.H := by
  rw [Fin.sum_univ_three]
  change _ ≤ ((log t.a + log t.b + t.H) - t.R) / 2 - 12 * P.eps * t.H
  have hs : 1 / P.s ≤ P.eps := (div_le_iff₀ P.s_pos).mpr
    ((by norm_num : (1 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
  have hH := t.H_pos
  have hp := P.epos
  linear_combination second_large bad / 2 + bad.2 / 2 + t.H * hs +
    (63 / 2) * (mul_nonneg hp.le hH.le)

variable (r : Record P t) {T : ℕ}

private lemma per_entry (hT : P.k ^ 2 ≤ T) (ℓ) :
    T * ((log (t.val ℓ) - log (radical (t.val ℓ))) / 2 - 4 * P.eps * t.H) ≤
      log ((r.factor ℓ).divisor P.eps T (P.J T)) := by
  have hp := P.epos
  have hJ : 3 * (P.J T : ℝ) + 1 ≤ P.eps * T := by
    have j : (P.J T : ℝ) ≤ P.rho * T := Nat.floor_le (mul_nonneg P.rho_pos.le (by positivity))
    have jt : 100 ≤ P.eps * T :=
      (hundred_le_eps_mul_k P).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k_le_T P hT)) hp.le)
    linarith only [j, jt, mul_le_mul_of_nonneg_right P.rho_le (Nat.cast_nonneg T)]
  have hE : 1 / (P.E : ℝ) ≤ 2 * P.eps := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos P))]
    have h : 3 ≤ P.eps * P.E := (div_le_iff₀' hp).mp (Nat.le_ceil _)
    linarith only [h]
  apply le_trans _ ((r.factor ℓ).log_divisor_lb hp.le hJ (entry_pos t ℓ) hE)
  gcongr
  exact entry_le t ℓ

lemma Probes.Record.good (bad : P.Bad t) (hT : P.k ^ 2 ≤ T) :
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      ((digitForm r.c).S P.eps T (P.J T) r.z) := by
  refine ⟨r.arch_all bad (T_pos P hT), ?_, ?_⟩
  · -- Saving
    refine ⟨fun ℓ => (r.factor ℓ).divisor P.eps T (P.J T),
      fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow P.epos.le)
        ((r.factor j).divisor_dvd_pow P.epos.le) ((entries_pairwise t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (r.arch_first bad (T_pos P hT) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => per_entry r hT ℓ))
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, sum_log_rad, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (T : ℝ) * gain bad
  · -- Disjoint row blocks
    intro ℓ h i j k
    rw [Form.S_apply, Form.S_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]

/-- Probe lemma (§§4.2–3). -/
theorem probeLemma : ProbeLemma := by
  intro P
  refine ⟨axis_le P, digitForm, fun c _ h => fits c h, ?_⟩
  intro t bad
  obtain ⟨r⟩ := exists_record P t
  exact ⟨r.c, r.z, r.small bad, r.eval_entry, fun _ h => r.good bad h⟩

end OAI.NumberTheory.ABC.Rational

end
end
