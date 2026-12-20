import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_Admissibility
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_Determinant
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Geometry_Slope_TangentMetric
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Fields_Kaehler

noncomputable section

open MeasureTheory Module Filter
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence

namespace BuchiSquareUniform

section GlobalField

variable {K V : Type} [Field K] [MeasurableSpace V]

def logPos (G : GloballyValuedField K V) (z : K) (v : V) : ℝ :=
  (|Real.log (G.abs v z)| + Real.log (G.abs v z)) / 2

def logNeg (G : GloballyValuedField K V) (z : K) (v : V) : ℝ :=
  (|Real.log (G.abs v z)| - Real.log (G.abs v z)) / 2

def heightG (G : GloballyValuedField K V) (z : K) : ℝ :=
  ∫ v, logPos G z v ∂G.μ

lemma logPos_eq_max (G : GloballyValuedField K V) (z : K) (v : V) :
    logPos G z v = max 0 (Real.log (G.abs v z)) := by
  unfold logPos
  rcases le_total (Real.log (G.abs v z)) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left h]; ring
  · rw [abs_of_nonneg h, max_eq_right h]; ring

lemma logNeg_eq_max (G : GloballyValuedField K V) (z : K) (v : V) :
    logNeg G z v = max 0 (-Real.log (G.abs v z)) := by
  unfold logNeg
  rcases le_total (Real.log (G.abs v z)) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]; ring
  · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]; ring

lemma logPos_nonneg (G : GloballyValuedField K V) (z : K) (v : V) :
    0 ≤ logPos G z v := by
  rw [logPos_eq_max]; exact le_max_left _ _

lemma logNeg_nonneg (G : GloballyValuedField K V) (z : K) (v : V) :
    0 ≤ logNeg G z v := by
  rw [logNeg_eq_max]; exact le_max_left _ _

lemma logPos_eq_log_max (G : GloballyValuedField K V) (z : K) (v : V) :
    logPos G z v = Real.log (max 1 (G.abs v z)) := by
  rw [logPos_eq_max]
  rcases le_or_gt (G.abs v z) 1 with h | h
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos ((G.abs v).nonneg z) h)]
  · rw [max_eq_right h.le, max_eq_right (Real.log_pos h).le]

lemma logPos_le_logPos_of_abs_le (G : GloballyValuedField K V) {x y : K} {v : V}
    (h : G.abs v x ≤ G.abs v y) : logPos G x v ≤ logPos G y v := by
  rw [logPos_eq_log_max, logPos_eq_log_max]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left 1 h)

lemma logNeg_eq_neg_log_of_lt_one (G : GloballyValuedField K V) {z : K} {v : V}
    (hlt : G.abs v z < 1) :
    logNeg G z v = -Real.log (G.abs v z) := by
  rw [logNeg_eq_max, max_eq_right]
  exact neg_nonneg.mpr (Real.log_nonpos ((G.abs v).nonneg z) hlt.le)

lemma logNeg_eq_zero_of_one_le (G : GloballyValuedField K V) {z : K} {v : V}
    (hle : 1 ≤ G.abs v z) :
    logNeg G z v = 0 := by
  rw [logNeg_eq_max, max_eq_left]
  exact neg_nonpos.mpr (Real.log_nonneg hle)

lemma integrable_logPos (G : GloballyValuedField K V) (z : K) :
    Integrable (logPos G z) G.μ := by
  unfold logPos
  exact (((G.integrable z).abs).add (G.integrable z)).div_const 2

lemma integrable_logNeg (G : GloballyValuedField K V) (z : K) :
    Integrable (logNeg G z) G.μ := by
  unfold logNeg
  exact (((G.integrable z).abs).sub (G.integrable z)).div_const 2

lemma integral_logNeg_eq_heightG (G : GloballyValuedField K V) (z : K) :
    ∫ v, logNeg G z v ∂G.μ = heightG G z := by
  unfold heightG
  have hsub : ∀ v, logPos G z v - logNeg G z v = Real.log (G.abs v z) := by
    intro v; unfold logPos logNeg; ring
  have h0 : ∫ v, (logPos G z v - logNeg G z v) ∂G.μ = 0 := by
    simp_rw [hsub]; exact G.prod_eq z
  rw [integral_sub (integrable_logPos G z) (integrable_logNeg G z)] at h0
  linarith

lemma logPos_sq (G : GloballyValuedField K V) (z : K) (v : V) :
    logPos G (z ^ 2) v = 2 * logPos G z v := by
  rw [logPos_eq_max, logPos_eq_max, map_pow, Real.log_pow, Nat.cast_ofNat]
  rcases le_total (Real.log (G.abs v z)) 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_left h, mul_zero]
  · rw [max_eq_right (by linarith), max_eq_right h]

lemma heightG_sq (G : GloballyValuedField K V) (z : K) :
    heightG G (z ^ 2) = 2 * heightG G z := by
  unfold heightG
  simp_rw [logPos_sq]
  exact integral_const_mul 2 _

lemma heightG_nonneg (G : GloballyValuedField K V) (z : K) :
    0 ≤ heightG G z :=
  integral_nonneg (fun v => logPos_nonneg G z v)

lemma abs_rat_le_one (G : GloballyValuedField K V) {v : V}
    (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1) (q : ℚ) :
    G.abs v (q : K) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (hrat q hq).le

lemma abs_sub_le_max (G : GloballyValuedField K V) (v : V) (x y : K) :
    G.abs v (x - y) ≤ max (G.abs v x) (G.abs v y) := by
  simpa [sub_eq_add_neg, AbsoluteValue.map_neg] using G.nonarch v x (-y)

lemma abs_add_eq_right_of_lt (G : GloballyValuedField K V) {v : V} {x y : K}
    (h : G.abs v x < G.abs v y) : G.abs v (x + y) = G.abs v y := by
  apply le_antisymm
  · exact (G.nonarch v x y).trans (max_le h.le le_rfl)
  · have h1 : G.abs v y = G.abs v ((x + y) - x) := by ring_nf
    rw [h1]
    have h2 := abs_sub_le_max G v (x + y) x
    rcases le_total (G.abs v (x + y)) (G.abs v x) with hle | hle
    · exfalso
      have := h2.trans (max_le hle le_rfl)
      linarith [h1 ▸ this]
    · exact h2.trans (max_le le_rfl hle)

lemma abs_add_eq_left_of_lt (G : GloballyValuedField K V) {v : V} {x y : K}
    (h : G.abs v y < G.abs v x) : G.abs v (x + y) = G.abs v x := by
  rw [add_comm]
  exact abs_add_eq_right_of_lt G h

lemma abs_sum_lt (G : GloballyValuedField K V) {v : V} {ι : Type*}
    (s : Finset ι) (f : ι → K) {r : ℝ} (hr : 0 < r)
    (hf : ∀ i ∈ s, G.abs v (f i) < r) : G.abs v (∑ i ∈ s, f i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (G.nonarch v _ _) (max_lt (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma abs_le_one_of_isAlgebraic [CharZero K] (G : GloballyValuedField K V) {v : V}
    (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1) {c : K} (hc : IsAlgebraic ℚ c) :
    G.abs v c ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp0, hpeval⟩ := hc
  set d := p.natDegree
  have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hsum : Polynomial.aeval c p =
      (p.coeff d : K) * c ^ d + ∑ i ∈ Finset.range d, (p.coeff i : K) * c ^ i := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
    simp only [Algebra.smul_def, eq_ratCast, d]
  rw [hpeval] at hsum
  have heq : (p.coeff d : K) * c ^ d = - ∑ i ∈ Finset.range d, (p.coeff i : K) * c ^ i := by
    linear_combination -hsum
  have hlhs : G.abs v ((p.coeff d : K) * c ^ d) = G.abs v c ^ d := by
    rw [map_mul, map_pow, hrat _ hlc, one_mul]
  have hrhs : G.abs v (- ∑ i ∈ Finset.range d, (p.coeff i : K) * c ^ i) < G.abs v c ^ d := by
    rw [AbsoluteValue.map_neg]
    refine abs_sum_lt G _ _ (pow_pos (zero_lt_one.trans hgt) d) fun i hi => ?_
    rw [map_mul, map_pow]
    have hcoeff : G.abs v (p.coeff i : K) ≤ 1 := abs_rat_le_one G hrat (p.coeff i)
    have hpow : G.abs v c ^ i < G.abs v c ^ d :=
      pow_lt_pow_right₀ hgt (Finset.mem_range.mp hi)
    exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg ((G.abs v).nonneg c) i) hcoeff) hpow
  rw [heq] at hlhs
  linarith

lemma abs_eq_one_of_isAlgebraic [CharZero K] (G : GloballyValuedField K V) {v : V}
    (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1) {c : K}
    (hc : IsAlgebraic ℚ c) (hc0 : c ≠ 0) :
    G.abs v c = 1 := by
  apply le_antisymm (abs_le_one_of_isAlgebraic G hrat hc)
  have hinv : G.abs v c⁻¹ ≤ 1 := abs_le_one_of_isAlgebraic G hrat hc.inv
  rw [map_inv₀] at hinv
  have hpos : 0 < G.abs v c := (G.abs v).pos hc0
  exact (inv_le_one_iff₀.mp hinv).resolve_left hpos.not_ge

section WithCharZero

variable [CharZero K]

lemma abs_der_le_of_le_one (G : GloballyValuedField K V) {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)} {v : V}
    (hball : ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    (D : Derivation ℚ K K) {z : K} (hz : G.abs v z ≤ 1) :
    G.abs v (D z) ≤ m v D := by
  have hunit : ∀ u : K, G.abs v u = 1 → G.abs v (D u) ≤ m v D := by
    intro u hu
    have h := (hball D (m v D)).mp le_rfl u (Or.inr hu)
    rwa [map_div₀, hu, div_one] at h
  rcases hz.eq_or_lt with heq | hlt
  · exact hunit z heq
  · have h1 : G.abs v (z + 1) = 1 := by
      have := abs_add_eq_right_of_lt G (x := z) (y := 1) (by simpa using hlt)
      simpa using this
    have hd : D (z + 1) = D z := by
      rw [map_add, D.map_one_eq_zero, add_zero]
    rw [← hd]
    exact hunit (z + 1) h1

lemma abs_der_le_max_sq (G : GloballyValuedField K V) {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)} {v : V}
    (hball : ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    (D : Derivation ℚ K K) (z : K) :
    G.abs v (D z) ≤ max 1 (G.abs v z) ^ 2 * m v D := by
  rcases le_or_gt (G.abs v z) 1 with hle | hgt
  · rw [max_eq_left hle, one_pow, one_mul]
    exact abs_der_le_of_le_one G hball D hle
  · have hz0 : z ≠ 0 := by
      intro h0; rw [h0, map_zero] at hgt; linarith
    have hinv : G.abs v z⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hgt.le
    have hDinv : G.abs v (D z⁻¹) ≤ m v D := abs_der_le_of_le_one G hball D hinv
    have hprod : D (z * z⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hz0, D.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hprod
    have hDz : D z = -(z ^ 2 * D z⁻¹) := by
      have : z⁻¹ * D z = -(z * D z⁻¹) := eq_neg_of_add_eq_zero_right (by linear_combination hprod)
      calc D z = z * (z⁻¹ * D z) := by field_simp [hz0]
        _ = z * -(z * D z⁻¹) := by rw [this]
        _ = -(z ^ 2 * D z⁻¹) := by ring
    rw [max_eq_right hgt.le, hDz, AbsoluteValue.map_neg, map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left hDinv (pow_nonneg ((G.abs v).nonneg z) 2)

lemma integral_log_det_le_zero [FiniteDimensional K (Derivation ℚ K K)]
    {G : GloballyValuedField K V} {m : AdelicMetric G (Derivation ℚ K K)}
    (hm : m.Good) (hmin : m.MinGE 0) {ι : Type} [Fintype ι]
    (b : Basis ι K (Derivation ℚ K K)) :
    ∫ v, Real.log ((m v).det b) ∂G.μ ≤ 0 := by
  have hdeg : 0 ≤ m.deg := by
    have h := hmin ⊥
    rw [hm.deg_sub_bot, sub_zero, zero_mul] at h
    exact h
  rw [hm.deg_eq b] at hdeg
  linarith

lemma det_basis_fin_one {G : GloballyValuedField K V}
    (m : AdelicMetric G (Derivation ℚ K K)) (v : V)
    (b : Basis (Fin 1) K (Derivation ℚ K K)) :
    (m v).det b = m v (b 0) := by
  rw [(m v).det_eq_prod (G.nonarch v) b]
  · simp
  · intro x i
    fin_cases i
    have hx : x = b.repr x 0 • b 0 := by
      simpa using (b.sum_repr x).symm
    conv_rhs => rw [hx, (m v).smul]
    exact le_rfl

lemma integral_log_der_le_zero [FiniteDimensional K (Derivation ℚ K K)]
    {G : GloballyValuedField K V} {m : AdelicMetric G (Derivation ℚ K K)}
    (hm : m.Good) (hmin : m.MinGE 0)
    (b : Basis (Fin 1) K (Derivation ℚ K K)) :
    ∫ v, Real.log (m v (b 0)) ∂G.μ ≤ 0 := by
  have h := integral_log_det_le_zero hm hmin b
  simp_rw [det_basis_fin_one] at h
  exact h

lemma abs_jac_le_det (G : GloballyValuedField K V) {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)} {v : V}
    (hball : ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    (b : Basis (Fin 2) K (Derivation ℚ K K))
    {z₀ z₁ : K} (h0 : G.abs v z₀ ≤ 1) (h1 : G.abs v z₁ ≤ 1) :
    G.abs v (b 0 z₀ * b 1 z₁ - b 1 z₀ * b 0 z₁) ≤ (m v).det b := by
  let f : Fin 2 → Module.Dual K (Derivation ℚ K K) :=
    ![{ toFun := fun D => D z₀
        map_add' := fun D₁ D₂ => rfl
        map_smul' := fun c D => rfl },
      { toFun := fun D => D z₁
        map_add' := fun D₁ D₂ => rfl
        map_smul' := fun c D => rfl }]
  have hf : ∀ i : Fin 2, ∀ D : Derivation ℚ K K, G.abs v (f i D) ≤ 1 * m v D := by
    intro i D
    rw [one_mul]
    fin_cases i
    · exact abs_der_le_of_le_one G hball D h0
    · exact abs_der_le_of_le_one G hball D h1
  have hdet := (m v).det_bound (G.nonarch v) f (fun _ => 1) (fun _ => zero_le_one) hf b
  have hmat : Matrix.det (Matrix.of fun i j : Fin 2 => f i (b j)) =
      b 0 z₀ * b 1 z₁ - b 1 z₀ * b 0 z₁ := by
    rw [Matrix.det_fin_two]
    simp [f]
  rw [hmat, Finset.prod_const_one, one_mul] at hdet
  exact hdet

def derivationBasisOfTranscendenceBasis {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι → K} (ha : IsTranscendenceBasis ℚ a) :
    Basis ι K (Derivation ℚ K K) :=
  (Fields.kaehlerBasis ha).dualBasis.map (GloballyValuedField.pair (k := ℚ) (K := K)).symm

lemma derivationBasisOfTranscendenceBasis_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι → K} (ha : IsTranscendenceBasis ℚ a) (i j : ι) :
    derivationBasisOfTranscendenceBasis ha i (a j) = if i = j then 1 else 0 := by
  have h1 : GloballyValuedField.pair (derivationBasisOfTranscendenceBasis ha i)
      (KaehlerDifferential.D ℚ K (a j)) =
      derivationBasisOfTranscendenceBasis ha i (a j) :=
    GloballyValuedField.pair_D _ _
  rw [← h1, derivationBasisOfTranscendenceBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [← Fields.kaehlerBasis_apply ha j, Basis.dualBasis_apply_self]
  simp only [eq_comm]

lemma der_eq_zero_iff_isAlgebraic {a : Fin 1 → K} (ha : IsTranscendenceBasis ℚ a) (z : K) :
    derivationBasisOfTranscendenceBasis ha 0 z = 0 ↔ IsAlgebraic ℚ z := by
  rw [← Fields.D_eq_zero (F := ℚ) (E := K)]
  let kb := Fields.kaehlerBasis ha
  have hrepr : KaehlerDifferential.D ℚ K z = kb.repr (KaehlerDifferential.D ℚ K z) 0 • kb 0 := by
    simpa using (kb.sum_repr (KaehlerDifferential.D ℚ K z)).symm
  have hval : derivationBasisOfTranscendenceBasis ha 0 z =
      kb.repr (KaehlerDifferential.D ℚ K z) 0 := by
    have h1 := GloballyValuedField.pair_D (derivationBasisOfTranscendenceBasis ha 0) z
    rw [← h1, derivationBasisOfTranscendenceBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact Basis.dualBasis_apply kb 0 (KaehlerDifferential.D ℚ K z)
  rw [hval]
  constructor
  · intro h0
    rw [hrepr, h0, zero_smul]
  · intro h0
    simp [h0]

end WithCharZero

end GlobalField

section BuchiEstimates

variable {K V : Type} [Field K] [MeasurableSpace V]

def Mval (G : GloballyValuedField K V) (X A : K) (v : V) : ℝ :=
  max 1 (max (G.abs v X) (G.abs v (X ^ 2 + A)))

def logM (G : GloballyValuedField K V) (X A : K) (v : V) : ℝ :=
  max (logPos G X v) (logPos G (X ^ 2 + A) v)

lemma integrable_logM (G : GloballyValuedField K V) (X A : K) :
    Integrable (logM G X A) G.μ := by
  have heq : logM G X A = fun v =>
      (logPos G X v + logPos G (X ^ 2 + A) v +
        |logPos G X v - logPos G (X ^ 2 + A) v|) / 2 := by
    funext v
    unfold logM
    rcases le_total (logPos G X v) (logPos G (X ^ 2 + A) v) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]
  exact (((integrable_logPos G X).add (integrable_logPos G (X ^ 2 + A))).add
    (((integrable_logPos G X).sub (integrable_logPos G (X ^ 2 + A))).abs)).div_const 2

lemma Mval_ge_one (G : GloballyValuedField K V) (X A : K) (v : V) :
    1 ≤ Mval G X A v := le_max_left _ _

lemma Mval_pos (G : GloballyValuedField K V) (X A : K) (v : V) :
    0 < Mval G X A v := lt_of_lt_of_le zero_lt_one (Mval_ge_one G X A v)

lemma abs_X_le_Mval (G : GloballyValuedField K V) (X A : K) (v : V) :
    G.abs v X ≤ Mval G X A v :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma abs_X2A_le_Mval (G : GloballyValuedField K V) (X A : K) (v : V) :
    G.abs v (X ^ 2 + A) ≤ Mval G X A v :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma abs_A_le_Mval_sq (G : GloballyValuedField K V) (X A : K) (v : V) :
    G.abs v A ≤ Mval G X A v ^ 2 := by
  have hA : A = (X ^ 2 + A) - X ^ 2 := by ring
  conv_lhs => rw [hA]
  refine (abs_sub_le_max G v (X ^ 2 + A) (X ^ 2)).trans (max_le ?_ ?_)
  · exact (abs_X2A_le_Mval G X A v).trans (le_self_pow₀ (Mval_ge_one G X A v) two_ne_zero)
  · rw [map_pow]
    exact pow_le_pow_left₀ ((G.abs v).nonneg X) (abs_X_le_Mval G X A v) 2

lemma logM_eq_log_Mval (G : GloballyValuedField K V) (X A : K) (v : V) :
    logM G X A v = Real.log (Mval G X A v) := by
  unfold logM Mval
  rw [logPos_eq_log_max, logPos_eq_log_max]
  have h1 : 0 < max 1 (G.abs v X) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2 : 0 < max 1 (G.abs v (X ^ 2 + A)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmax : max (max 1 (G.abs v X)) (max 1 (G.abs v (X ^ 2 + A))) =
      max 1 (max (G.abs v X) (G.abs v (X ^ 2 + A))) := by
    apply le_antisymm
    · exact max_le (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
        (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
    · exact max_le ((le_max_left _ _).trans (le_max_left _ _))
        (max_le ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_right _ _)))
  rw [← hmax]
  rcases le_total (max 1 (G.abs v X)) (max 1 (G.abs v (X ^ 2 + A))) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log h1 h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log h2 h)]

lemma logM_nonneg (G : GloballyValuedField K V) (X A : K) (v : V) :
    0 ≤ logM G X A v := by
  rw [logM_eq_log_Mval]
  exact Real.log_nonneg (Mval_ge_one G X A v)

section BuchiCharZero

variable [CharZero K]

lemma abs_Y_sq_le_Mval (G : GloballyValuedField K V) {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    {v : V} (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1) (n : Fin 26) :
    G.abs v (Y n ^ 2) ≤ Mval G X A v := by
  have heq : Y n ^ 2 = ((n.val ^ 2 : ℚ) : K) + ((2 * n.val : ℚ) : K) * X + (X ^ 2 + A) := by
    rw [hY n]; push_cast; ring
  rw [heq]
  refine (G.nonarch v _ _).trans (max_le ((G.nonarch v _ _).trans (max_le ?_ ?_)) ?_)
  · exact (abs_rat_le_one G hrat _).trans (Mval_ge_one G X A v)
  · rw [map_mul]
    exact (mul_le_of_le_one_left ((G.abs v).nonneg X) (abs_rat_le_one G hrat _)).trans
      (abs_X_le_Mval G X A v)
  · exact abs_X2A_le_Mval G X A v

lemma Mval_le_max_three (G : GloballyValuedField K V) {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    {v : V} (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1)
    {r s t : Fin 26} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
    Mval G X A v ≤ max (G.abs v (Y r ^ 2)) (max (G.abs v (Y s ^ 2)) (G.abs v (Y t ^ 2))) := by
  set rq : ℚ := (r.val : ℚ)
  set sq : ℚ := (s.val : ℚ)
  set tq : ℚ := (t.val : ℚ)
  set Δ : ℚ := (rq - sq) * (sq - tq) * (tq - rq)
  have hΔ : Δ ≠ 0 := by
    have h1 : rq ≠ sq := by simp only [rq, sq]; exact_mod_cast Fin.val_ne_of_ne hrs
    have h2 : sq ≠ tq := by simp only [sq, tq]; exact_mod_cast Fin.val_ne_of_ne hst
    have h3 : tq ≠ rq := by simp only [tq, rq]; exact_mod_cast Fin.val_ne_of_ne htr
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h3)
  set U := max (G.abs v (Y r ^ 2)) (max (G.abs v (Y s ^ 2)) (G.abs v (Y t ^ 2)))
  have hlin : ∀ a b c : ℚ,
      G.abs v ((a : K) * Y r ^ 2 + (b : K) * Y s ^ 2 + (c : K) * Y t ^ 2) ≤ U := by
    intro a b c
    refine (G.nonarch v _ _).trans (max_le ((G.nonarch v _ _).trans (max_le ?_ ?_)) ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) (abs_rat_le_one G hrat a)).trans
        (le_max_left _ _)
    · rw [map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) (abs_rat_le_one G hrat b)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) (abs_rat_le_one G hrat c)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have h1 : (1 : ℝ) ≤ U := by
    have hid : ((-Δ : ℚ) : K) * 1 =
        ((sq - tq : ℚ) : K) * Y r ^ 2 + ((tq - rq : ℚ) : K) * Y s ^ 2 +
        ((rq - sq : ℚ) : K) * Y t ^ 2 := by
      rw [hY r, hY s, hY t]; simp only [rq, sq, tq, Δ]; push_cast; ring
    have habs : G.abs v (((-Δ : ℚ) : K) * 1) = 1 := by
      rw [mul_one, hrat (-Δ) (neg_ne_zero.mpr hΔ)]
    rw [← habs, hid]
    exact hlin _ _ _
  have hX : G.abs v X ≤ U := by
    have hid : ((2 * Δ : ℚ) : K) * X =
        ((sq ^ 2 - tq ^ 2 : ℚ) : K) * Y r ^ 2 + ((tq ^ 2 - rq ^ 2 : ℚ) : K) * Y s ^ 2 +
        ((rq ^ 2 - sq ^ 2 : ℚ) : K) * Y t ^ 2 := by
      rw [hY r, hY s, hY t]; simp only [rq, sq, tq, Δ]; push_cast; ring
    have habs : G.abs v (((2 * Δ : ℚ) : K) * X) = G.abs v X := by
      rw [map_mul, hrat (2 * Δ) (mul_ne_zero (by norm_num) hΔ), one_mul]
    rw [← habs, hid]
    exact hlin _ _ _
  have hX2A : G.abs v (X ^ 2 + A) ≤ U := by
    have hid : ((-Δ : ℚ) : K) * (X ^ 2 + A) =
        ((sq * tq * (sq - tq) : ℚ) : K) * Y r ^ 2 +
        ((tq * rq * (tq - rq) : ℚ) : K) * Y s ^ 2 +
        ((rq * sq * (rq - sq) : ℚ) : K) * Y t ^ 2 := by
      rw [hY r, hY s, hY t]; simp only [rq, sq, tq, Δ]; push_cast; ring
    have habs : G.abs v (((-Δ : ℚ) : K) * (X ^ 2 + A)) = G.abs v (X ^ 2 + A) := by
      rw [map_mul, hrat (-Δ) (neg_ne_zero.mpr hΔ), one_mul]
    rw [← habs, hid]
    exact hlin _ _ _
  exact max_le h1 (max_le hX hX2A)

lemma card_lt_Mval_le_two (G : GloballyValuedField K V) {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    {v : V} (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1) :
    (Finset.univ.filter fun n : Fin 26 => G.abs v (Y n ^ 2) < Mval G X A v).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨r, hr, s, hs, t, ht, hrs, hrt, hst⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hs ht
  have hM := Mval_le_max_three G hY hrat hrs hst hrt.symm
  have hlt : max (G.abs v (Y r ^ 2)) (max (G.abs v (Y s ^ 2)) (G.abs v (Y t ^ 2))) <
      Mval G X A v := max_lt hr (max_lt hs ht)
  linarith

lemma card_lt_one_le_two (G : GloballyValuedField K V) {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    {v : V} (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1) :
    (Finset.univ.filter fun n : Fin 26 => G.abs v (Y n) < 1).card ≤ 2 := by
  refine (Finset.card_le_card ?_).trans (card_lt_Mval_le_two G hY hrat)
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
  rw [map_pow]
  have hsq : G.abs v (Y n) ^ 2 < 1 := by
    nlinarith [(G.abs v).nonneg (Y n)]
  exact lt_of_lt_of_le hsq (Mval_ge_one G X A v)

lemma sum_logPos_sq_ge (G : GloballyValuedField K V) {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    {v : V} (hrat : ∀ q : ℚ, q ≠ 0 → G.abs v (q : K) = 1) :
    24 * logM G X A v ≤ ∑ n : Fin 26, logPos G (Y n ^ 2) v := by
  let bad := Finset.univ.filter fun n : Fin 26 => G.abs v (Y n ^ 2) < Mval G X A v
  let good := Finset.univ.filter fun n : Fin 26 => ¬ (G.abs v (Y n ^ 2) < Mval G X A v)
  have hbad : bad.card ≤ 2 := card_lt_Mval_le_two G hY hrat
  have hcard : bad.card + good.card = 26 := by
    simpa only [bad, good, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 26)))
        (p := fun n => G.abs v (Y n ^ 2) < Mval G X A v)
  have hgood : 24 ≤ good.card := by omega
  calc 24 * logM G X A v
      ≤ (good.card : ℝ) * logM G X A v :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgood) (logM_nonneg G X A v)
    _ = ∑ _n ∈ good, logM G X A v := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ good, logPos G (Y n ^ 2) v := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
        rw [logM_eq_log_Mval, logPos_eq_log_max]
        exact Real.log_le_log (Mval_pos G X A v) (hn.trans (le_max_right 1 _))
    _ ≤ ∑ n : Fin 26, logPos G (Y n ^ 2) v :=
        Finset.sum_le_univ_sum_of_nonneg (fun n => logPos_nonneg G (Y n ^ 2) v)

lemma twelve_mul_integral_logM_le_sum_logNeg (G : GloballyValuedField K V)
    {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A) :
    12 * ∫ v, logM G X A v ∂G.μ ≤ ∑ n : Fin 26, ∫ v, logNeg G (Y n) v ∂G.μ := by
  have hint_lhs : Integrable (fun v => 24 * logM G X A v) G.μ :=
    (integrable_logM G X A).const_mul 24
  have hint_rhs : Integrable (fun v => ∑ n : Fin 26, logPos G (Y n ^ 2) v) G.μ :=
    integrable_finsetSum _ fun n _ => integrable_logPos G (Y n ^ 2)
  have hle : ∫ v, 24 * logM G X A v ∂G.μ ≤
      ∫ v, (∑ n : Fin 26, logPos G (Y n ^ 2) v) ∂G.μ := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [G.ae_rat] with v hrat
    exact sum_logPos_sq_ge G hY hrat
  rw [integral_const_mul, integral_finsetSum _ (fun n _ => integrable_logPos G (Y n ^ 2))] at hle
  have hsum : (∑ n : Fin 26, ∫ v, logPos G (Y n ^ 2) v ∂G.μ) =
      2 * ∑ n : Fin 26, ∫ v, logNeg G (Y n) v ∂G.μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_logNeg_eq_heightG]
    exact heightG_sq G (Y n)
  linarith

lemma integral_logM_pos (G : GloballyValuedField K V) {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    {n₀ : Fin 26} (hpos : 0 < heightG G (Y n₀)) :
    0 < ∫ v, logM G X A v ∂G.μ := by
  have hle : heightG G (Y n₀ ^ 2) ≤ ∫ v, logM G X A v ∂G.μ := by
    refine integral_mono_ae (integrable_logPos G (Y n₀ ^ 2)) (integrable_logM G X A) ?_
    filter_upwards [G.ae_rat] with v hrat
    rw [logPos_eq_log_max, logM_eq_log_Mval]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (Mval_ge_one G X A v) (abs_Y_sq_le_Mval G hY hrat n₀))
  rw [heightG_sq] at hle
  linarith

end BuchiCharZero

end BuchiEstimates

end BuchiSquareUniform
