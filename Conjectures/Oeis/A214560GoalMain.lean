import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaConstantJetEncoding.Transcendence_Arith_AlgHeight_Int
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_BoundedHeight
import Conjectures.EmberEdisonNumberTheory.OaiVojtaValuativeDomination.Geometry_LogDifferential_Isometry
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_InvariantTheory_TensorCertificate
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_TensorSlopeBound
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Foliation_SlopeTransfer
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Geometry_Slope_TangentSlopeBound
import Conjectures.MathEncyclopedia.BuchiSquareUniform.GlobalFieldHelpers
import Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian

/-
Problem A214560, https://oeis.org/A214560
Frozen statement credited to The Formal Conjectures Authors, Apache-2.0.
Original proof using logarithmic derivatives of a bounded number of powers of two.
The arithmetic limit and tangent estimates are from the verified Ember Edison
modules above. The determinant integral and derivative estimate are from
BuchiSquareUniform.GlobalFieldHelpers.
-/

open Filter Topology

namespace ZeroDigits

structure World (k : ℕ) (K : Type) [Field K] [CharZero K] where
  u : Ultrafilter ℕ
  N : ℕ → ℕ
  n : ℕ → ℕ
  e : Option (Fin k) → ℕ → ℕ
  rate : Option (Fin k) → ℝ
  y : K
  X : Option (Fin k) → K
  emb : K →+* Germ (u : Filter ℕ) ℚ
  big : Tendsto (fun t => (N t : ℝ)) u atTop
  top : e none = N
  ele : ∀ i t, e i t ≤ N t
  size : ∀ t, n t ^ 2 < 2 ^ N t ∧ 2 ^ N t ≤ 2 * n t ^ 2
  lim : ∀ i, Tendsto (fun t => (e i t : ℝ) / N t) u (𝓝 (rate i))
  rtop : rate none = 1
  range_rate : ∀ i, rate i ∈ Set.Icc (0 : ℝ) 1
  repX : ∀ i, emb (X i) = ↑(fun t => (2 : ℚ) ^ e i t)
  repY : emb y = ↑(fun t => (n t : ℚ))
  gen : IntermediateField.adjoin ℚ (insert y (Set.range X)) = ⊤
  xne : ∀ i, X i ≠ 0
  yne : y ≠ 0
  eqn : y ^ 2 + 1 + ∑ i : Fin k, X (some i) = X none
  pos : ∀ (s : Finset (Fin k)) (z : K), z ^ 2 + 1 + ∑ i ∈ s, X (some i) ≠ 0

structure Euler {k : ℕ} {K : Type} [Field K] [CharZero K] (w : World k K) where
  D : Derivation ℚ K K
  a : Option (Fin k) → ℚ
  top : a none = 1
  bounds : ∀ i, a i ∈ Set.Icc (0 : ℚ) 1
  same : ∀ i, w.rate i = 1 → a i = 1
  act : ∀ i, D (w.X i) = (a i : K) * w.X i

variable {k : ℕ} {K : Type} [Field K] [CharZero K]

inductive Tiny (w : World k K) (E : Euler w) : ℕ → K → Prop
  | base : Tiny w E 0 w.y
  | zero (r : ℕ) : Tiny w E r 0
  | plus {r : ℕ} {x z : K} : Tiny w E r x → Tiny w E r z → Tiny w E r (x + z)
  | scale {r : ℕ} {x : K} (c : ℚ) : Tiny w E r x → Tiny w E r ((c : K) * x)
  | more {r : ℕ} {x : K} : Tiny w E (r+1) x → Tiny w E r x
  | step {r : ℕ} {x z : K} : Tiny w E r x →
      (z = 1 ∨ ∃ i : Fin k, E.a (some i) ≠ 1 ∧ z = w.X (some i)) →
      Tiny w E (r+1) (x * (z / w.y ^ 2))

def Descent (w : World k K) (E : Euler w) : Prop :=
  ∃ (B : K → Prop) (m : ℕ), B w.y ∧
    (∀ z, B z → ∀ c : ℚ, B (E.D z - (c : K) * z)) ∧
    ∀ z, B z → Tiny w E m z → z = 0

end ZeroDigits

-- BEGIN world
namespace ZeroDigits
namespace WorldProof

theorem fixed (x : ℕ) (h : ∀ i : ℕ, ∃ n > i, (Nat.digits 2 (n^2)).count 0 ≤ x) :
    ∃ k : ℕ, ∀ i : ℕ, ∃ n > i, (Nat.digits 2 (n^2)).count 0 = k := by
  induction x with
  | zero =>
    refine ⟨0, fun i => ?_⟩
    obtain ⟨n, hn, hc⟩ := h i
    exact ⟨n, hn, Nat.eq_zero_of_le_zero hc⟩
  | succ x ih =>
    by_cases hp : ∀ i : ℕ, ∃ n > i, (Nat.digits 2 (n^2)).count 0 ≤ x
    · exact ih hp
    push Not at hp
    obtain ⟨m, hm⟩ := hp
    refine ⟨x+1, fun i => ?_⟩
    obtain ⟨n, hn, hc⟩ := h (max m i)
    exact ⟨n, lt_of_le_of_lt (le_max_right _ _) hn,
      le_antisymm hc (hm n (lt_of_le_of_lt (le_max_left _ _) hn))⟩

theorem holes (l : List ℕ) (h : ∀ d ∈ l, d < 2) :
    ∃ e : Fin (l.count 0) → ℕ, (∀ i, e i ≤ l.length) ∧
      Nat.ofDigits 2 l + 1 + ∑ i, 2 ^ e i = 2 ^ l.length := by
  induction l with
  | nil =>
    simp only [List.count_nil]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | cons d l ih =>
    obtain ⟨e, he, hsum⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hd := h d List.mem_cons_self
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · rw [List.count_cons_self]
      refine ⟨Fin.cons 0 (fun i => e i + 1), ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simpa using he j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, pow_zero, pow_succ, ← Finset.sum_mul,
          Nat.ofDigits_cons, List.length_cons]
        omega
    · rw [show (1 :: l).count 0 = l.count 0 by simp]
      refine ⟨fun i => e i + 1, fun i => Nat.succ_le_succ (he i), ?_⟩
      simp only [pow_succ, ← Finset.sum_mul, Nat.ofDigits_cons, List.length_cons]
      omega

theorem repr {k n : ℕ} (h : (Nat.digits 2 (n^2)).count 0 = k) :
    ∃ f : Fin k → ℕ, (∀ i, f i ≤ (Nat.digits 2 (n^2)).length) ∧
      n^2 + 1 + ∑ i, 2 ^ f i = 2 ^ (Nat.digits 2 (n^2)).length := by
  have hh := holes (Nat.digits 2 (n^2)) fun _ hd => Nat.digits_lt_base (by decide) hd
  rwa [Nat.ofDigits_digits, h] at hh

theorem limits {k : ℕ} (u : Ultrafilter ℕ) (N : ℕ → ℕ) (e : Option (Fin k) → ℕ → ℕ)
    (hn : ∀ t, 0 < N t) (he : ∀ i t, e i t ≤ N t) (ht : e none = N) :
    ∃ rate : Option (Fin k) → ℝ, (∀ i, rate i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto (fun t => (e i t : ℝ) / N t) u (𝓝 (rate i))) ∧ rate none = 1 := by
  have hr (i : Option (Fin k)) : ∃ r ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun t => (e i t : ℝ) / N t) u (𝓝 r) := by
    let f := fun t => (e i t : ℝ) / N t
    apply isCompact_Icc.ultrafilter_le_nhds' (Ultrafilter.map f u)
    apply Ultrafilter.mem_map.mpr
    apply Eventually.of_forall
    intro t
    change (e i t : ℝ) / N t ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by positivity, (div_le_one (by exact_mod_cast hn t : (0 : ℝ) < N t)).2
      (by exact_mod_cast he i t)⟩
  choose rate hs hl using hr
  refine ⟨rate, hs, hl, tendsto_nhds_unique (hl none) ?_⟩
  rw [ht]
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun t => (div_self (by exact_mod_cast (hn t).ne' :
    (N t : ℝ) ≠ 0)).symm

theorem countable {L : Type} [Field L] [CharZero L] (s : Set L) (hs : s.Countable) :
    Countable (IntermediateField.adjoin ℚ s) := by
  have : Countable s := hs.to_subtype
  let f := fun p : MvPolynomial s ℚ × MvPolynomial s ℚ =>
    MvPolynomial.aeval (Subtype.val : s → L) p.1 /
      MvPolynomial.aeval (Subtype.val : s → L) p.2
  apply Set.countable_coe_iff.mpr
  apply (Set.countable_range f).mono
  intro z hz
  obtain ⟨r, t, he⟩ := (IntermediateField.mem_adjoin_iff ℚ z).mp hz
  exact ⟨(r, t), he.symm⟩

theorem generated {L : Type} [Field L] [CharZero L] {ι : Type}
    (K : IntermediateField ℚ L) (y : K) (X : ι → K)
    (hg : K = IntermediateField.adjoin ℚ (insert (y : L) (Set.range fun i => (X i : L)))) :
    IntermediateField.adjoin ℚ (insert y (Set.range X)) = ⊤ := by
  let A := IntermediateField.adjoin ℚ (insert y (Set.range X))
  have hle : K ≤ IntermediateField.lift A := by
    refine le_trans (le_of_eq hg) (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro z (rfl | ⟨i, rfl⟩)
    · exact (IntermediateField.mem_lift y).mpr
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
    · exact (IntermediateField.mem_lift (X i)).mpr
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  exact eq_top_iff.mpr fun z _ => (IntermediateField.mem_lift z).mp (hle z.property)

theorem eqgerm {k : ℕ} (u : Ultrafilter ℕ) (n : ℕ → ℕ) (e : Option (Fin k) → ℕ → ℕ)
    (heq : ∀ t, n t ^ 2 + 1 + ∑ i : Fin k, 2 ^ e (some i) t = 2 ^ e none t) :
    (↑(fun t => (n t : ℚ)) : Germ (u : Filter ℕ) ℚ) ^ 2 + 1 +
      ∑ i : Fin k, (↑(fun t => (2 : ℚ) ^ e (some i) t) : Germ (u : Filter ℕ) ℚ) =
      ↑(fun t => (2 : ℚ) ^ e none t) := by
  have hh : (fun t => (n t : ℚ)) ^ 2 + 1 +
      ∑ i : Fin k, (fun t => (2 : ℚ) ^ e (some i) t) =
      (fun t => (2 : ℚ) ^ e none t) := by
    funext t
    simp only [Pi.add_apply, Pi.pow_apply, Pi.one_apply, Finset.sum_apply]
    exact_mod_cast heq t
  have h' := congrArg (Germ.coeRingHom (u : Filter ℕ)) hh
  simp only [map_add, map_pow, map_one, map_sum] at h'
  exact h'

end WorldProof
theorem makeWorld (x : ℕ) (h : ∀ i : ℕ, ∃ n > i, (Nat.digits 2 (n^2)).count 0 ≤ x) :
    ∃ (k : ℕ) (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      Nonempty (World k K) := by
  obtain ⟨k, hk⟩ := WorldProof.fixed x h
  choose n hn hc using fun t : ℕ => hk (2^t)
  have hnp (t : ℕ) : 0 < n t := lt_trans (by positivity) (hn t)
  let N := fun t => (Nat.digits 2 (n t ^ 2)).length
  have hN (t : ℕ) : t < N t := by
    apply (Nat.lt_digits_length_iff (by decide : 1 < 2) _).mpr
    exact le_trans (hn t).le (Nat.le_self_pow (by decide) _)
  choose f hf heq using fun t => WorldProof.repr (hc t)
  let e : Option (Fin k) → ℕ → ℕ := fun i => i.elim N (fun j t => f t j)
  have he (i) (t) : e i t ≤ N t := by
    cases i with
    | none => exact le_rfl
    | some j => exact hf t j
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨rate, hrate, hlim, htop⟩ :=
    WorldProof.limits u N e (fun t => lt_of_le_of_lt (Nat.zero_le _) (hN t)) he rfl
  let G := Germ (u : Filter ℕ) ℚ
  let Y : G := ↑(fun t => (n t : ℚ))
  let Z : Option (Fin k) → G := fun i => ↑(fun t => (2 : ℚ) ^ e i t)
  have hZ (i) : 0 < Z i :=
    Germ.coe_pos.mpr (Eventually.of_forall fun t => by change (0 : ℚ) < 2 ^ e i t; positivity)
  have hY : 0 < Y :=
    Germ.coe_pos.mpr (Eventually.of_forall fun t => by change (0 : ℚ) < n t; exact_mod_cast hnp t)
  let K := IntermediateField.adjoin ℚ (insert Y (Set.range Z))
  let y : K := ⟨Y, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩
  let X : Option (Fin k) → K := fun i =>
    ⟨Z i, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have hK : Countable K := WorldProof.countable _ ((Set.countable_range Z).insert Y)
  refine ⟨k, K, inferInstance, inferInstance, hK, ⟨{
    u := u
    N := N
    n := n
    e := e
    rate := rate
    y := y
    X := X
    emb := K.val.toRingHom
    big := ?_
    top := rfl
    ele := he
    size := ?_
    lim := hlim
    rtop := htop
    range_rate := hrate
    repX := fun _ => rfl
    repY := rfl
    gen := WorldProof.generated K y X rfl
    xne := ?_
    yne := ?_
    eqn := ?_
    pos := ?_
  }⟩⟩
  · have hb : Tendsto N atTop atTop := tendsto_atTop_mono (fun t => (hN t).le) tendsto_id
    exact tendsto_natCast_atTop_atTop.comp (hb.mono_left (Ultrafilter.of_le _))
  · exact fun t => ⟨Nat.lt_base_pow_length_digits (by decide),
      Nat.base_pow_length_digits_le 2 _ (by decide) (pow_ne_zero _ (hnp t).ne')⟩
  · exact fun i h0 => (hZ i).ne' (congrArg Subtype.val h0)
  · exact fun h0 => hY.ne' (congrArg Subtype.val h0)
  · apply K.val.injective
    rw [map_add, map_add, map_pow, map_one, map_sum]
    exact WorldProof.eqgerm u n e heq
  · intro s z hz
    have hh := congrArg K.val hz
    rw [map_add, map_add, map_pow, map_one, map_sum, map_zero] at hh
    have hp : 0 < (K.val z) ^ 2 + 1 := by positivity
    exact (add_pos_of_pos_of_nonneg hp
      (Finset.sum_nonneg fun i (_ : i ∈ s) => (hZ (some i)).le)).ne' hh

end ZeroDigits
-- END world

-- BEGIN euler
namespace ZeroDigits
namespace EulerBuild

open Module

lemma choosePositive (s : Finset ℝ) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ a ∈ s, 0 < a → 0 < L a := by
  classical
  let B := Module.Free.chooseBasis ℚ ℝ
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  have dense : DenseRange (Pi.map (fun _ : ι => (fun q : ℚ => (q : ℝ)))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hid : B.constr ℚ B = LinearMap.id := B.constr_eq ℚ (fun _ => rfl)
  have evt : ∀ᶠ f : ι → ℝ in 𝓝 (B : ι → ℝ),
      ∀ a ∈ s, 0 < a → 0 < B.constr ℚ f a := by
    refine (eventually_all_finset s).2 fun a _ => ?_
    by_cases ha : 0 < a
    · have hc : Continuous (fun f : ι → ℝ => B.constr ℚ f a) := by
        simp only [Basis.constr_apply, Finsupp.sum, Rat.smul_def]
        exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
      have hh : 0 < B.constr ℚ B a := by rw [hid]; exact ha
      exact (hc.continuousAt.eventually (lt_mem_nhds hh)).mono fun _ h _ => h
    · exact Eventually.of_forall (fun _ h => False.elim (ha h))
  obtain ⟨f, hf⟩ := dense.mem_nhds (show
    {g : ι → ℝ | ∀ a ∈ s, 0 < a → 0 < B.constr ℚ g a} ∈ 𝓝 (B : ι → ℝ) from evt)
  refine ⟨B.constr ℚ f, fun a ha hp => ?_⟩
  have he : (B.constr ℚ f a : ℝ) =
      B.constr ℚ (Pi.map (fun _ : ι => fun q : ℚ => (q : ℝ)) f) a := by
    simp only [Basis.constr_apply, Finsupp.sum, Rat.cast_sum, Pi.map_apply,
      smul_eq_mul, Rat.cast_mul, Rat.smul_def]
  exact Rat.cast_pos (K := ℝ) |>.mp (by rw [he]; exact hf a ha hp)

variable {k : ℕ} {K : Type} [Field K] [CharZero K]

lemma weights (w : World k K) :
    ∃ χ : ℝ →ₗ[ℚ] ℚ, χ 1 = 1 ∧ ∀ i, χ (w.rate i) ∈ Set.Icc (0 : ℚ) 1 := by
  classical
  let s : Finset ℝ := insert 1 ((Finset.univ.image w.rate) ∪
    (Finset.univ.image (fun i => 1 - w.rate i)))
  obtain ⟨L,hL⟩ := choosePositive s
  have hp : 0 < L 1 := hL _ (by simp [s]) one_pos
  have hn : ∀ x ∈ s, 0 ≤ x → 0 ≤ L x := by
    intro x hx hx0
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h, map_zero]
    exact (hL _ hx h).le
  refine ⟨(L 1)⁻¹ • L, ?_, fun i => ?_⟩
  · simp [hp.ne']
  · have hl : 0 ≤ L (w.rate i) :=
      hn _ (by simp [s]) (w.range_rate i).1
    have hu : 0 ≤ L (1 - w.rate i) :=
      hn _ (by simp [s]) (sub_nonneg.mpr (w.range_rate i).2)
    rw [map_sub, sub_nonneg] at hu
    simp only [Set.mem_Icc, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.mpr hp.le) hl, (inv_mul_le_iff₀ hp).2 (by simpa)⟩

open OAI.NumberTheory.Transcendence.Fields

lemma onIndependent {I : Type} (x v : I → K) (hx : AlgebraicIndependent ℚ x) :
    ∃ D : Derivation ℚ K K, ∀ i, D (x i) = v i := by
  classical
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset hx.to_subtype_range
  let f : K → K := Function.extend x v (fun _ => 0)
  let b := kaehlerBasis hb
  let A := b.constr K (fun i : t => f i)
  refine ⟨KaehlerDifferential.linearMapEquivDerivation ℚ K A, fun i => ?_⟩
  let j : t := ⟨x i, ht (Set.mem_range_self i)⟩
  change A (KaehlerDifferential.D ℚ K (j : K)) = _
  rw [← kaehlerBasis_apply hb j]
  change b.constr K (fun z : t => f z) (b j) = _
  rw [Basis.constr_basis]
  exact hx.injective.extend_apply v _ i

lemma coeffGap {I : Type} [DecidableEq I] (s : Finset I) (j : I) (hj : j ∈ s)
    (c : I → ℚ) (B : ℕ) (hB : ∑ i ∈ s.erase j, |c i| < 2 ^ B * |c j|)
    (e : I → ℕ) (he : ∀ i ∈ s.erase j, e i + B ≤ e j) :
    ∑ i ∈ s, c i * (2 : ℚ) ^ e i ≠ 0 := by
  intro hz
  rw [← Finset.sum_erase_add _ _ hj] at hz
  have h := Finset.abs_sum_le_sum_abs (fun i => c i * (2 : ℚ) ^ e i) (s.erase j)
  rw [eq_neg_of_add_eq_zero_left hz, abs_neg] at h
  simp only [abs_mul, abs_pow, abs_of_pos (show (0 : ℚ) < 2 by norm_num)] at h
  have h2 : (0 : ℚ) < 2 := by norm_num
  have hle : (2 : ℚ) ^ B * (|c j| * 2 ^ e j) ≤ (∑ i ∈ s.erase j, |c i|) * 2 ^ e j := by
    refine (mul_le_mul_of_nonneg_left h (pow_pos h2 B).le).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (he i hi)) (abs_nonneg _)
  rw [← mul_assoc] at hle
  exact not_lt_of_ge hle (mul_lt_mul_of_pos_right hB (pow_pos h2 _))

lemma equalPowers {I : Type} (u : Ultrafilter ℕ) (s : Finset I) (hs : s.Nonempty)
    (c : I → ℚ) (hc : ∀ i ∈ s, c i ≠ 0) (e : I → ℕ → ℕ)
    (hz : ∀ᶠ t in u, ∑ i ∈ s, c i * (2 : ℚ) ^ e i t = 0) :
    ∃ i j : I, i ≠ j ∧ ∃ d : ℕ, ∀ᶠ t in u, e i t + d = e j t := by
  classical
  have mx : ∀ᶠ t in u, ∃ j ∈ (s : Set I), ∀ i ∈ s, e i t ≤ e j t :=
    Eventually.of_forall (fun t => s.exists_max_image (fun i => e i t) hs)
  obtain ⟨j, hj, hjmax⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := u) (P := fun j t => ∀ i ∈ s, e i t ≤ e j t) s.finite_toSet).1 mx
  have hjc := abs_pos.mpr (hc j hj)
  obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt ((∑ i ∈ s.erase j, |c i|) / |c j|)
    (show (1 : ℚ) < 2 by norm_num)
  by_contra hh
  have sep : ∀ᶠ t in u, ∀ i ∈ s.erase j, e i t + B ≤ e j t := by
    refine (eventually_all_finset _).2 fun i hi => ?_
    obtain ⟨hij,his⟩ := Finset.mem_erase.mp hi
    have ne : ∀ᶠ t in u, ∀ d ∈ Finset.range B, e i t + d ≠ e j t :=
      (eventually_all_finset _).2 (fun d _ =>
        Ultrafilter.eventually_not.mpr fun h => hh ⟨i,j,hij,d,h⟩)
    filter_upwards [ne, hjmax] with t h hmax
    have hle := hmax i his
    by_contra! hb
    exact h _ (Finset.mem_range.mpr (show e j t - e i t < B by omega)) (by omega)
  obtain ⟨t,hsep,he⟩ := (sep.and hz).exists
  exact coeffGap s j hj c B ((div_lt_iff₀ hjc).1 hB) (fun i => e i t) hsep he

def separate (w : World k K) (s : Finset (Option (Fin k))) : Prop :=
  ∀ m n : Option (Fin k) → ℕ, (∀ i ∉ s, m i = n i) → ∀ d : ℕ,
    (∀ᶠ t in w.u, (∑ i, w.e i t * m i) + d = ∑ i, w.e i t * n i) → m = n

lemma monRep (w : World k K) {I : Type} [Fintype I] (f : I → Option (Fin k)) (m : I → ℕ) :
    w.emb (∏ i, w.X (f i) ^ m i) = Germ.coeRingHom (w.u : Filter ℕ)
      (fun t => (2 : ℚ) ^ (∑ i, w.e (f i) t * m i)) := by
  have h : (fun t => (2 : ℚ) ^ (∑ i, w.e (f i) t * m i)) =
      ∏ i, (fun t => (2 : ℚ) ^ w.e (f i) t) ^ m i := by
    ext t
    simp only [Finset.prod_apply, Pi.pow_apply, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [h, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  exact congrArg (fun z => z ^ m i) (w.repX _)

lemma zeroSum (w : World k K) {I J : Type} [Fintype I] (f : I → Option (Fin k))
    (s : Finset J) (c : J → ℚ) (m : J → I → ℕ)
    (hz : ∑ j ∈ s, algebraMap ℚ K (c j) * ∏ i, w.X (f i) ^ m j i = 0) :
    ∀ᶠ t in w.u, ∑ j ∈ s, c j * (2 : ℚ) ^ (∑ i, w.e (f i) t * m j i) = 0 := by
  let G := Germ.coeRingHom (w.u : Filter ℕ) (R := ℚ)
  have hQ : w.emb.comp (algebraMap ℚ K) = G.comp (Pi.constRingHom ℕ ℚ) :=
    Subsingleton.elim _ _
  have aux : G (∑ j ∈ s, (fun _ : ℕ => c j) *
      (fun t => (2 : ℚ) ^ (∑ i, w.e (f i) t * m j i))) = G 0 := by
    rw [map_zero, ← map_zero w.emb, ← hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, monRep]
    exact congrArg (fun z => z * G (fun t => (2 : ℚ) ^ (∑ i, w.e (f i) t * m j i)))
      (DFunLike.congr_fun hQ.symm (c j))
  have ev := Germ.coe_eq.mp aux
  filter_upwards [ev] with t h
  simpa only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply] using h

lemma independent (w : World k K) (s : Finset (Option (Fin k))) (hs : separate w s) :
    AlgebraicIndependent ℚ (fun i : s => w.X i) := by
  classical
  refine algebraicIndependent_iff.mpr fun p hz => ?_
  by_contra hp
  have hpoly : MvPolynomial.aeval (fun i : s => w.X i) p =
      ∑ j ∈ p.support, algebraMap ℚ K (p.coeff j) * ∏ i : s, w.X i ^ j i := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rw [hpoly] at hz
  have ht := zeroSum w (fun i : s => i) p.support (fun j => p.coeff j)
    (fun j i => j i) hz
  obtain ⟨m,n,hmn,d,h⟩ := equalPowers w.u p.support
    (MvPolynomial.support_nonempty.mpr hp) (fun j => p.coeff j)
    (fun _ hj => MvPolynomial.mem_support_iff.mp hj)
    (fun j t => ∑ i : s, w.e i t * j i) ht
  let up (q : s →₀ ℕ) (i : Option (Fin k)) := if hi : i ∈ s then q ⟨i,hi⟩ else 0
  have hup (q : s →₀ ℕ) (t : ℕ) :
      (∑ i, w.e i t * up q i) = ∑ i : s, w.e i t * q i := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [up,hi]),
      ← Finset.sum_coe_sort]
    simp [up]
  have hu : up m = up n := by
    apply hs _ _ (fun i hi => by simp [up,hi]) d
    simpa only [hup] using h
  apply hmn
  ext i
  simpa [up] using congrFun hu i

lemma maxSeparate (w : World k K) : ∃ s, separate w s ∧
    ∀ i ∉ s, ¬separate w (insert i s) := by
  classical
  let T := Finset.univ.filter (separate w)
  have he : separate w ∅ := fun m n h _ _ => funext (fun i => h i (by simp))
  obtain ⟨s,hs,hm⟩ := T.exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  refine ⟨s,(Finset.mem_filter.mp hs).2, fun i hi hh => ?_⟩
  have hn := hm (insert i s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  rw [Finset.card_insert_of_notMem hi] at hn
  exact Nat.not_succ_le_self _ hn

lemma scaleEquality (w : World k K) (m n : Option (Fin k) → ℕ) (d : ℕ)
    (h : ∀ᶠ t in w.u, (∑ i, w.e i t * m i) + d = ∑ i, w.e i t * n i) :
    (∏ i, w.X i ^ m i) * 2 ^ d = ∏ i, w.X i ^ n i := by
  let G := Germ.coeRingHom (w.u : Filter ℕ) (R := ℚ)
  have h2 : w.emb 2 = G (fun _ => 2) := by
    change w.emb 2 = G 2
    rw [map_ofNat, map_ofNat]
  apply w.emb.injective
  rw [map_mul, map_pow, h2, monRep w (fun i => i) m, monRep w (fun i => i) n]
  change G _ * G _ ^ d = G _
  rw [← map_pow, ← map_mul]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with t ht
  simp only [Pi.mul_apply, Pi.pow_apply, ← pow_add, ht]

lemma slopeLimit (w : World k K) (m : Option (Fin k) → ℕ) (d : ℕ) :
    Tendsto (fun t => (((∑ i, w.e i t * m i) + d : ℕ) : ℝ) / w.N t)
      w.u (𝓝 (∑ i, m i • w.rate i)) := by
  have he : Tendsto (fun t => ∑ i, m i • ((w.e i t : ℝ) / w.N t))
      w.u (𝓝 (∑ i, m i • w.rate i)) :=
    tendsto_finsetSum _ (fun i _ => (w.lim i).const_smul (m i))
  have hd : Tendsto (fun t => (d : ℝ) / w.N t) w.u (𝓝 0) :=
    tendsto_const_nhds.div_atTop w.big
  have hh := he.add hd
  rw [add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, add_div, Finset.sum_div,
    nsmul_eq_mul]
  exact congrArg (· + (d : ℝ) / w.N t) (Finset.sum_congr rfl (fun i _ => by
    rw [← mul_div_assoc, mul_comm]))

lemma slopeEquality (w : World k K) (m n : Option (Fin k) → ℕ) (d : ℕ)
    (h : ∀ᶠ t in w.u, (∑ i, w.e i t * m i) + d = ∑ i, w.e i t * n i)
    (χ : ℝ →ₗ[ℚ] ℚ) :
    (∑ i, (m i : K) * (χ (w.rate i) : K)) =
      ∑ i, (n i : K) * (χ (w.rate i) : K) := by
  have he : (∑ i, m i • w.rate i) = ∑ i, n i • w.rate i := by
    refine tendsto_nhds_unique_of_eventuallyEq (slopeLimit w m d) (slopeLimit w n 0) ?_
    filter_upwards [h] with t ht
    simp only [ht, Nat.add_zero]
  have he' := congrArg (fun x => (χ x : K)) he
  simp only [map_sum, map_nsmul] at he'
  simpa only [Rat.cast_sum, nsmul_eq_mul, Rat.cast_mul,
    Rat.cast_natCast] using he'

lemma dlogMul (D : Derivation ℚ K K) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x*y) / (x*y) = D x / x + D y / y := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma dlogPow (D : Derivation ℚ K K) (x : K) (hx : x ≠ 0) (m : ℕ) :
    D (x ^ m) / x ^ m = (m : K) * (D x / x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, dlogMul D _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma dlogProd {I : Type} (s : Finset I) (D : Derivation ℚ K K) (x : I → K)
    (hx : ∀ i, x i ≠ 0) (m : I → ℕ) :
    D (∏ i ∈ s, x i ^ m i) / (∏ i ∈ s, x i ^ m i) =
      ∑ i ∈ s, (m i : K) * (D (x i) / x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : ∏ i ∈ s, x i ^ m i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      dlogMul D _ _ (pow_ne_zero _ (hx a)) hn, ih, dlogPow D _ (hx a)]

lemma dlogEquality (w : World k K) (m n : Option (Fin k) → ℕ) (d : ℕ)
    (h : ∀ᶠ t in w.u, (∑ i, w.e i t * m i) + d = ∑ i, w.e i t * n i)
    (D : Derivation ℚ K K) :
    (∑ i, (m i : K) * (D (w.X i) / w.X i)) =
      ∑ i, (n i : K) * (D (w.X i) / w.X i) := by
  have hp : (∏ i, w.X i ^ m i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (w.xne i))
  have hz : D ((2 : K) ^ d) = 0 := by
    simpa using D.map_natCast (2^d)
  rw [← dlogProd Finset.univ D w.X w.xne, ← dlogProd Finset.univ D w.X w.xne,
    ← scaleEquality w m n d h, dlogMul D _ _ hp (pow_ne_zero _ two_ne_zero),
    hz, zero_div, add_zero]

lemma discrepancy (w : World k K) (m n : Option (Fin k) → ℕ) (d : ℕ)
    (h : ∀ᶠ t in w.u, (∑ i, w.e i t * m i) + d = ∑ i, w.e i t * n i)
    (D : Derivation ℚ K K) (χ : ℝ →ₗ[ℚ] ℚ) :
    (∑ i, ((m i : K) - n i) * (D (w.X i) / w.X i - χ (w.rate i))) = 0 := by
  have hD := dlogEquality w m n d h D
  have hχ := slopeEquality w m n d h χ
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hD, hχ, sub_self]

lemma action (w : World k K) (χ : ℝ →ₗ[ℚ] ℚ) :
    ∃ D : Derivation ℚ K K, ∀ i, D (w.X i) = (χ (w.rate i) : K) * w.X i := by
  classical
  obtain ⟨s,hs,hmax⟩ := maxSeparate w
  obtain ⟨D,hD⟩ := onIndependent (fun j : s => w.X j)
    (fun j : s => (χ (w.rate j) : K) * w.X j) (independent w s hs)
  have hbase (j) (hj : j ∈ s) : D (w.X j) = (χ (w.rate j) : K) * w.X j :=
    hD ⟨j,hj⟩
  refine ⟨D, fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact hbase i hi
  obtain ⟨m,n,hoff,d,h,hmn⟩ : ∃ m n : Option (Fin k) → ℕ,
      (∀ j ∉ insert i s, m j = n j) ∧ ∃ d : ℕ,
      (∀ᶠ t in w.u, (∑ j, w.e j t * m j) + d = ∑ j, w.e j t * n j) ∧ m ≠ n := by
    by_contra hn
    apply hmax i hi
    intro m n hm d hd
    by_contra hne
    exact hn ⟨m,n,hm,d,hd,hne⟩
  have hne : m i ≠ n i := by
    intro he
    apply hmn
    apply hs m n _ d h
    intro j hj
    by_cases hji : j = i
    · exact hji.symm ▸ he
    exact hoff j (by simp [hji,hj])
  have hc : (m i : K) - n i ≠ 0 :=
    sub_ne_zero.mpr (fun hcast => hne (Nat.cast_injective hcast))
  have hsum := discrepancy w m n d h D χ
  rw [Finset.sum_eq_single i] at hsum
  · exact (div_eq_iff (w.xne i)).mp (sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hc))
  · intro j _ hji
    by_cases hj : j ∈ s
    · rw [(div_eq_iff (w.xne j)).mpr (hbase j hj), sub_self, mul_zero]
    rw [hoff j (by simp [hji,hj]), sub_self, zero_mul]
  · exact fun hnot => False.elim (hnot (Finset.mem_univ i))

end EulerBuild

theorem makeEuler {k : ℕ} {K : Type} [Field K] [CharZero K] (w : World k K) :
    Nonempty (Euler w) := by
  obtain ⟨χ,hχ,hb⟩ := EulerBuild.weights w
  obtain ⟨D,hD⟩ := EulerBuild.action w χ
  exact ⟨⟨D, fun i => χ (w.rate i), by rw [w.rtop,hχ], hb,
    fun _ hi => by rw [hi,hχ], hD⟩⟩
end ZeroDigits
-- END euler

-- BEGIN eigen
namespace ZeroDigits
namespace Eig

variable {k : ℕ} {K : Type} [Field K] [CharZero K] {w : World k K}
variable (E : Euler w)

noncomputable def shift (b : ℚ) : K →ₗ[ℚ] K :=
  E.D.toLinearMap - b • LinearMap.id

lemma shift_eval (b : ℚ) (x : K) : shift E b x = E.D x - (b : K) * x := by
  simp [shift, Rat.smul_def]

lemma rat_action (a : ℚ) (x : K) : E.D ((a : K) * x) = (a : K) * E.D x := by
  simpa only [Rat.smul_def] using E.D.map_smul a x

lemma shift_comm (a b : ℚ) (x : K) : shift E a (shift E b x) = shift E b (shift E a x) := by
  simp only [shift_eval, map_sub, rat_action]
  ring

noncomputable def walk : List ℚ → K →ₗ[ℚ] K
  | [] => LinearMap.id
  | b :: l => (walk l).comp (shift E b)

lemma walk_cons (b : ℚ) (l : List ℚ) (x : K) :
    walk E (b :: l) x = walk E l (shift E b x) := by
  rw [walk, LinearMap.comp_apply]

lemma walk_pull (b : ℚ) (l u : List ℚ) (x : K) :
    walk E (l ++ b :: u) x = walk E (l ++ u) (shift E b x) := by
  induction l generalizing x with
  | nil => exact walk_cons E b u x
  | cons a l ih =>
    rw [List.cons_append, List.cons_append, walk_cons, walk_cons, ih, shift_comm E b]

structure Stable (P : K → Prop) : Prop where
  zero : P 0
  plus : ∀ {x z : K}, P x → P z → P (x + z)
  scale : ∀ (a : ℚ) {x : K}, P x → P ((a : K) * x)

def Flush (m : ℕ) (p : ℚ) (x : K) : Prop :=
  ∃ s : Finset ℚ, (∀ b ∈ s, b < p) ∧
    ∀ l : List ℚ, (∀ b ∈ s, b ∈ l) → Tiny w E m (walk E l x)

lemma walk_stable (m : ℕ) (l : List ℚ) :
    Stable (fun x => Tiny w E m (walk E l x)) := by
  constructor
  · rw [map_zero]
    exact .zero _
  · intro x z hx hz
    rw [map_add]
    exact .plus hx hz
  · intro a x hx
    have h := (walk E l).map_smul a x
    simp only [Rat.smul_def] at h
    rw [h]
    exact .scale a hx

lemma flush_stable (m : ℕ) (p : ℚ) : Stable (Flush E m p) := by
  constructor
  · exact ⟨∅, by simp, fun l _ => (walk_stable E m l).zero⟩
  · rintro x z ⟨s, bs, hs⟩ ⟨t, bt, ht⟩
    refine ⟨s ∪ t, ?_, fun l hl => (walk_stable E m l).plus (hs l ?_) (ht l ?_)⟩
    · exact fun b hb => (Finset.mem_union.mp hb).elim (bs b) (bt b)
    · exact fun b hb => hl b (Finset.mem_union_left _ hb)
    · exact fun b hb => hl b (Finset.mem_union_right _ hb)
  · rintro a x ⟨s, bs, hs⟩
    exact ⟨s, bs, fun l hl => (walk_stable E m l).scale a (hs l hl)⟩

lemma flush_pre {m : ℕ} {b p : ℚ} {x : K} (bp : b < p) (h : Flush E m b (shift E b x)) :
    Flush E m p x := by
  obtain ⟨s, bs, hs⟩ := h
  refine ⟨insert b s, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact bp
    · exact (bs d hd).trans bp
  intro l hl
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp (hl b (Finset.mem_insert_self ..))
  rw [walk_pull]
  apply hs
  intro c hc
  have hmem := hl c (Finset.mem_insert_of_mem hc)
  simpa only [List.mem_append, List.mem_cons, (bs c hc).ne, false_or] using hmem

noncomputable def excess : K :=
  (1 + ∑ i : Fin k, (((1 - E.a (some i) : ℚ) : K) * w.X (some i))) / w.y ^ 2

lemma excess_eq : E.D (w.y ^ 2) = w.y ^ 2 * (1 + excess E) := by
  have h := congrArg E.D w.eqn
  simp only [map_add, E.D.map_one_eq_zero, add_zero, map_sum, E.act, E.top, Rat.cast_one,
    one_mul] at h
  rw [← w.eqn] at h
  rw [excess, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 w.yne)]
  simp only [Rat.cast_sub, Rat.cast_one, sub_mul, one_mul, Finset.sum_sub_distrib]
  linear_combination h

def Atom (r : ℕ) (b c : ℚ) (x : K) : Prop :=
  Tiny w E r x ∧ E.D x = (b : K) * x + (c : K) * (x * excess E)

lemma atom_base : Atom E 0 (1/2) (1/2) w.y := by
  refine ⟨.base, ?_⟩
  have h := excess_eq E
  rw [sq, E.D.leibniz, smul_eq_mul] at h
  push_cast
  apply mul_left_cancel₀ w.yne
  linear_combination h / 2

lemma atom_step {r : ℕ} {b c a : ℚ} {x z : K} (hx : Atom E r b c x)
    (hz : z = 1 ∨ ∃ i : Fin k, E.a (some i) ≠ 1 ∧ z = w.X (some i))
    (hd : E.D z = (a : K) * z) :
    Atom E (r + 1) (b + a - 1) (c - 1) (x * (z / w.y ^ 2)) := by
  refine ⟨.step hx.1 hz, ?_⟩
  rw [E.D.leibniz, E.D.leibniz_div, hd, excess_eq E, hx.2]
  simp only [smul_eq_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  field_simp [w.yne]
  ring

omit [CharZero K] in
lemma Stable.sum {P : K → Prop} (hp : Stable P) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hp.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hp.plus (hf a (Finset.mem_insert_self ..))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma atom_excess {P : K → Prop} (hp : Stable P) {r : ℕ} {b c : ℚ} {x : K}
    (hx : Atom E r b c x)
    (ht : ∀ {d f : ℚ} {z : K}, d < b → Atom E (r+1) d f z → P z) :
    P (x * excess E) := by
  rw [excess, add_div, Finset.sum_div, mul_add, Finset.mul_sum]
  refine hp.plus (ht (d := b + 0 - 1) (by linarith)
    (atom_step E hx (Or.inl rfl) (by simp))) ?_
  apply hp.sum
  intro i _
  by_cases ha : E.a (some i) = 1
  · simpa only [ha, sub_self, Rat.cast_zero, zero_mul, zero_div, mul_zero] using hp.zero
  have hb : b + E.a (some i) - 1 < b := by
    linarith [(E.bounds (some i)).2.lt_of_ne ha]
  have h := hp.scale (1 - E.a (some i))
    (ht hb (atom_step E hx (Or.inr ⟨i, ha, rfl⟩) (E.act _)))
  convert h using 1
  ring

lemma tiny_le {m r : ℕ} {x : K} (h : m ≤ r) (hx : Tiny w E r x) : Tiny w E m x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact ih (.more hx)

lemma walk_high (m : ℕ) (l : List ℚ) {r : ℕ} {b c : ℚ} {x : K}
    (hr : m ≤ r) (hx : Atom E r b c x) : Tiny w E m (walk E l x) := by
  induction l generalizing r b c x with
  | nil =>
    rw [walk, LinearMap.id_apply]
    exact tiny_le E hr hx.1
  | cons a l ih =>
    rw [walk_cons]
    have h := walk_stable E m l
    have eq : shift E a x = ((b - a : ℚ) : K) * x + (c : K) * (x * excess E) := by
      rw [shift_eval, hx.2, Rat.cast_sub]
      ring
    rw [eq]
    exact h.plus (h.scale _ (ih hr hx)) (h.scale _ (atom_excess E h hx fun _ hz =>
      ih (Nat.le_succ_of_le hr) hz))

lemma atom_flush (m t : ℕ) {r : ℕ} {b c p : ℚ} {x : K} (hr : m ≤ r + t)
    (hb : b < p) (hx : Atom E r b c x) : Flush E m p x := by
  induction t generalizing r b c p x with
  | zero =>
    exact ⟨∅, by simp, fun l _ => walk_high E m l hr hx⟩
  | succ t ih =>
    apply flush_pre E hb
    have h := flush_stable E m b
    rw [shift_eval, hx.2, add_sub_cancel_left]
    exact h.scale c (atom_excess E h hx fun hd hz => ih (by omega) hd hz)

lemma walk_kernel (h : Descent w E) : ∃ l : List ℚ, l.Nodup ∧ walk E l w.y = 0 := by
  obtain ⟨B, m, hy, hb, hz⟩ := h
  obtain ⟨s, _, hs⟩ := atom_flush E m m (by omega) (p := 1) (by norm_num) (atom_base E)
  have hw : ∀ l : List ℚ, ∀ x : K, B x → B (walk E l x) := by
    intro l
    induction l with
    | nil =>
      intro x hx
      rwa [walk, LinearMap.id_apply]
    | cons a l ih =>
      intro x hx
      rw [walk_cons, shift_eval]
      exact ih _ (hb x hx a)
  exact ⟨s.toList, s.nodup_toList, hz _ (hw _ w.y hy) (hs _ fun i hi =>
    Finset.mem_toList.mpr hi)⟩

def Root (b : ℚ) (x : K) : Prop := E.D x = (b : K) * x

inductive Band (P : ℚ → Prop) : K → Prop
  | zero : Band P 0
  | single {b : ℚ} {x : K} : P b → Root E b x → Band P x
  | plus {x z : K} : Band P x → Band P z → Band P (x + z)

variable {E} {P Q : ℚ → Prop} {x z : K} {b a : ℚ}

lemma root_zero (E : Euler w) (b : ℚ) : Root E b 0 := by
  simp [Root]

lemma Root.plus (hx : Root E b x) (hz : Root E b z) : Root E b (x + z) := by
  unfold Root at *
  rw [map_add, hx, hz, mul_add]

lemma Root.scale (hx : Root E b x) (c : ℚ) : Root E b ((c : K) * x) := by
  unfold Root at *
  rw [rat_action, hx]
  ring

lemma Root.mul (hx : Root E b x) (hz : Root E a z) : Root E (b + a) (x * z) := by
  unfold Root at *
  rw [E.D.leibniz, hx, hz, smul_eq_mul, smul_eq_mul, Rat.cast_add]
  ring

lemma Root.step (hx : Root E b x) (c : ℚ) :
    shift E c x = ((b - c : ℚ) : K) * x := by
  rw [shift_eval, hx, Rat.cast_sub, sub_mul]

lemma Band.scale (hx : Band E P x) (c : ℚ) : Band E P ((c : K) * x) := by
  induction hx with
  | zero =>
    rw [mul_zero]
    exact .zero
  | single hb h => exact .single hb (h.scale _)
  | plus _ _ ih jh =>
    rw [mul_add]
    exact .plus ih jh

lemma Band.sub (hx : Band E P x) (hz : Band E P z) : Band E P (x - z) := by
  simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul, sub_eq_add_neg]
    using hx.plus (hz.scale (-1))

lemma Band.mono (hx : Band E P x) (h : ∀ d, P d → Q d) : Band E Q x := by
  induction hx with
  | zero => exact .zero
  | single hb hr => exact .single (h _ hb) hr
  | plus _ _ ih jh => exact .plus ih jh

lemma Band.product {R : ℚ → Prop} (hx : Band E P x) (hz : Band E Q z)
    (h : ∀ a b, P a → Q b → R (a + b)) : Band E R (x * z) := by
  induction hx with
  | zero =>
    rw [zero_mul]
    exact .zero
  | single ha hr =>
    induction hz with
    | zero =>
      rw [mul_zero]
      exact .zero
    | single hb hs => exact .single (h _ _ ha hb) (hr.mul hs)
    | plus _ _ ih jh =>
      rw [mul_add]
      exact .plus ih jh
  | plus _ _ ih jh =>
    rw [add_mul]
    exact .plus ih jh

lemma Band.pre (hx : Band E P x) (hb : ∀ d, P d → d ≠ b) :
    ∃ z, Band E P z ∧ shift E b z = x := by
  induction hx with
  | zero => exact ⟨0, .zero, map_zero _⟩
  | @single d x hd hr =>
    have hz := hr.scale (d - b)⁻¹
    refine ⟨_, .single hd hz, ?_⟩
    rw [hz.step, ← mul_assoc, ← Rat.cast_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hb d hd)),
      Rat.cast_one, one_mul]
  | plus _ _ ih jh =>
    obtain ⟨u, hu, ui⟩ := ih
    obtain ⟨v, hv, vi⟩ := jh
    exact ⟨_, hu.plus hv, by rw [map_add, ui, vi]⟩

lemma band_kernel {l : List ℚ} (hl : l.Nodup) (hx : walk E l x = 0) :
    Band E (· ∈ l) x := by
  induction l generalizing x with
  | nil =>
    rw [walk, LinearMap.id_apply] at hx
    rw [hx]
    exact .zero
  | cons d l ih =>
    rw [List.nodup_cons] at hl
    rw [walk_cons] at hx
    obtain ⟨v, hv, he⟩ := (ih hl.2 hx).pre (b := d) (fun z hz h => hl.1 (h ▸ hz))
    have hr : Root E d (x - v) := by
      have h : shift E d (x - v) = 0 := by rw [map_sub, he, sub_self]
      rw [shift_eval] at h
      exact sub_eq_zero.mp h
    have h1 : Band E (· ∈ d :: l) (x - v) := .single (List.mem_cons_self ..) hr
    have h2 : Band E (· ∈ d :: l) v := hv.mono fun _ hz => List.mem_cons_of_mem _ hz
    simpa only [sub_add_cancel] using h1.plus h2

lemma Band.split (hx : Band E P x) (b : ℚ) :
    ∃ z v, Root E b z ∧ Band E (fun d => P d ∧ d ≠ b) v ∧ x = z + v := by
  induction hx with
  | zero => exact ⟨0, 0, root_zero E b, .zero, (zero_add _).symm⟩
  | @single d x hd hr =>
    by_cases h : d = b
    · subst d
      exact ⟨x, 0, hr, .zero, (add_zero _).symm⟩
    · exact ⟨0, x, root_zero E b, .single ⟨hd, h⟩ hr, (zero_add _).symm⟩
  | plus _ _ ih jh =>
    obtain ⟨z₁, v₁, hz₁, hv₁, he₁⟩ := ih
    obtain ⟨z₂, v₂, hz₂, hv₂, he₂⟩ := jh
    exact ⟨_, _, hz₁.plus hz₂, hv₁.plus hv₂, by rw [he₁, he₂, add_add_add_comm]⟩

lemma Band.low {s : Finset ℚ} (hx : Band E (· ∈ s) x) :
    ∃ (b : ℚ) (z v : K), b ≤ 0 ∧ Root E b z ∧ (b < 0 → z ≠ 0) ∧
      Band E (b < ·) v ∧ x = z + v := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    let t : Finset ℚ := insert 0 s
    have ht : (0 : ℚ) ∈ t := Finset.mem_insert_self ..
    let b := t.min' ⟨0, ht⟩
    have hb : b ≤ 0 := t.min'_le 0 ht
    obtain ⟨z, v, hz, hv, rfl⟩ := hx.split b
    by_cases h : b < 0 ∧ z = 0
    · have hmem : b ∈ s :=
        (Finset.mem_insert.mp (t.min'_mem ⟨0, ht⟩)).resolve_left h.1.ne
      rw [h.2, zero_add]
      exact ih _ (Finset.erase_ssubset hmem)
        (hv.mono fun _ hd => Finset.mem_erase.mpr ⟨hd.2, hd.1⟩)
    · refine ⟨b, z, v, hb, hz, fun h1 h2 => h ⟨h1, h2⟩, hv.mono ?_, rfl⟩
      exact fun d hd => (t.min'_le d (Finset.mem_insert_of_mem hd.1)).lt_of_ne hd.2.symm

lemma Band.killer (hx : Band E P x) :
    ∃ s : Finset ℚ, (∀ b ∈ s, P b) ∧
       ∀ l : List ℚ, (∀ b ∈ s, b ∈ l) → walk E l x = 0 := by
  induction hx with
  | zero => exact ⟨∅, by simp, fun _ _ => map_zero _⟩
  | @single d x hd hr =>
    refine ⟨{d}, by simpa using hd, ?_⟩
    intro l hl
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp (hl d (Finset.mem_singleton_self _))
    rw [walk_pull, hr.step, sub_self, Rat.cast_zero, zero_mul, map_zero]
  | plus _ _ ih jh =>
    obtain ⟨s, hs, ks⟩ := ih
    obtain ⟨t, ht, kt⟩ := jh
    refine ⟨s ∪ t, fun d hd => (Finset.mem_union.mp hd).elim (hs _) (ht _), ?_⟩
    intro l hl
    rw [map_add, ks l (fun d hd => hl d (Finset.mem_union_left _ hd)),
      kt l (fun d hd => hl d (Finset.mem_union_right _ hd)), zero_add]

lemma Root.sep (hr : Root E b x) (hx : Band E (b < ·) x) : x = 0 := by
  obtain ⟨s, hs, ks⟩ := hx.killer
  have hand : ∀ l : List ℚ, (∀ d ∈ l, b < d) → walk E l x = 0 → x = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ h
      rwa [walk, LinearMap.id_apply] at h
    | cons d l ih =>
      intro hl h
      have he : (↑(b - d) : K) ≠ 0 :=
        Rat.cast_ne_zero.mpr (sub_ne_zero.mpr (hl _ (List.mem_cons_self ..)).ne)
      have hlin := (walk E l).map_smul (b - d) x
      simp only [Rat.smul_def] at hlin
      rw [walk_cons, hr.step, hlin] at h
      exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        ((mul_eq_zero.mp h).resolve_left he)
  exact hand s.toList (fun d hd => hs d (Finset.mem_toList.mp hd))
    (ks _ fun d hd => Finset.mem_toList.mpr hd)

lemma band_stable (E : Euler w) (P : ℚ → Prop) : Stable (Band E P) :=
  ⟨.zero, fun hx hz => hx.plus hz, fun a {_} hx => hx.scale a⟩

lemma root_stable (E : Euler w) (b : ℚ) : Stable (Root E b) :=
  ⟨root_zero E b, fun hx hz => hx.plus hz, fun a {_} hx => hx.scale a⟩

lemma square_tail {v : K} (hz : Root E b z) (hv : Band E (b < ·) v) :
    Band E (b + b < ·) ((z + v) ^ 2 - z ^ 2) := by
  have h : Band E (· = b) z := .single rfl hz
  rw [show (z+v)^2 - z^2 = z*v + v*z + v*v by ring]
  exact ((h.product hv fun _ _ ha hd => by linarith).plus
    (hv.product h fun _ _ ha hd => by linarith)).plus
    (hv.product hv fun _ _ ha hd => by linarith)

lemma root_top (E : Euler w) : Root E 1 (w.X none) := by
  rw [Root, E.act, E.top]

lemma root_one (E : Euler w) : Root E 0 1 := by
  simp [Root]

lemma root_sq (hz : Root E b z) : Root E (b + b) (z ^ 2) := by
  rw [sq]
  exact hz.mul hz

lemma square_neg (E : Euler w) (hb : b < 0) : Band E (b + b < ·) (w.y ^ 2) := by
  have ht : Band E (b + b < ·) (w.X none) := .single (by linarith) (root_top E)
  have hu : Band E (b + b < ·) 1 := .single (by linarith) (root_one E)
  have hs : Band E (b + b < ·) (∑ i : Fin k, w.X (some i)) := by
    apply (band_stable E _).sum
    intro i _
    exact .single (b := E.a (some i)) (by linarith [(E.bounds (some i)).1]) (E.act _)
  have he : w.y ^ 2 = w.X none - 1 - ∑ i : Fin k, w.X (some i) := by
    linear_combination w.eqn
  rw [he]
  exact (ht.sub hu).sub hs

lemma square_zero (hz : Root E 0 z) (hy : Band E (0 < ·) (w.y ^ 2 - z ^ 2)) :
    False := by
  let s := Finset.univ.filter (fun i : Fin k => E.a (some i) = 0)
  let t := Finset.univ.filter (fun i : Fin k => ¬ E.a (some i) = 0)
  have hs : Root E 0 (∑ i ∈ s, w.X (some i)) := by
    apply (root_stable E _).sum
    intro i hi
    rw [Root, E.act, (Finset.mem_filter.mp hi).2]
  have ht : Band E (0 < ·) (∑ i ∈ t, w.X (some i)) := by
    apply (band_stable E _).sum
    intro i hi
    exact .single ((E.bounds (some i)).1.lt_of_ne (Ne.symm (Finset.mem_filter.mp hi).2)) (E.act _)
  have he : (∑ i ∈ s, w.X (some i)) + (∑ i ∈ t, w.X (some i)) = ∑ i : Fin k, w.X (some i) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hx : Band E (0 < ·) (w.X none) := .single zero_lt_one (root_top E)
  have hz2 : Root E 0 (z ^ 2) := by simpa only [zero_add] using root_sq hz
  apply w.pos s z
  apply ((hz2.plus (root_one E)).plus hs).sep
  have h : z ^ 2 + 1 + ∑ i ∈ s, w.X (some i) =
      w.X none - (∑ i ∈ t, w.X (some i)) - (w.y ^ 2 - z ^ 2) := by
    linear_combination w.eqn + he
  rw [h]
  exact (hx.sub ht).sub hy

end Eig

theorem noDescent {k : ℕ} {K : Type} [Field K] [CharZero K] (w : World k K)
    (E : Euler w) (h : Descent w E) : False := by
  obtain ⟨l, hl, he⟩ := Eig.walk_kernel E h
  have hs : Eig.Band E (· ∈ l.toFinset) w.y :=
    (Eig.band_kernel hl he).mono fun _ hi => List.mem_toFinset.mpr hi
  obtain ⟨b, z, v, hb, hz, hne, hv, hy⟩ := hs.low
  have hu : Eig.Band E (b + b < ·) (w.y ^ 2 - z ^ 2) := by
    rw [hy]
    exact Eig.square_tail hz hv
  rcases hb.eq_or_lt with rfl | hneg
  · rw [zero_add] at hu
    exact Eig.square_zero hz hu
  · have hs2 : Eig.Band E (b + b < ·) (z ^ 2) := by
      simpa only [sub_sub_cancel] using (Eig.square_neg E hneg).sub hu
    exact pow_ne_zero 2 (hne hneg) ((Eig.root_sq hz).sep hs2)
end ZeroDigits
-- END eigen

-- BEGIN metric
namespace ZeroDigits
open MeasureTheory Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open BuchiSquareUniform
noncomputable section
namespace Metric
variable {K V : Type} [Field K] [CharZero K] [MeasurableSpace V] {k : ℕ}

def row (x : K) : Dual K (Derivation ℚ K K) where
  toFun D := D x / x
  map_add' D D' := by simp [add_div]
  map_smul' a D := by simp [mul_div_assoc]

lemma sep (w : World k K) (D : Derivation ℚ K K)
    (h : ∀ i, row (w.X i) D = 0) : D = 0 := by
  have hx (i) : D (w.X i) = 0 := (div_eq_zero_iff.mp (h i)).resolve_right (w.xne i)
  have hy : D w.y = 0 := by
    have h' := congrArg D w.eqn
    simp only [map_add, map_sum, hx, Derivation.map_one_eq_zero,
      Derivation.leibniz_pow, Finset.sum_const_zero, add_zero, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul] at h'
    simpa [w.yne] using h'
  ext x
  change D x = 0
  have ht : x ∈ IntermediateField.adjoin ℚ (insert w.y (Set.range w.X)) := by
    rw [w.gen]
    exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction ℚ (motive := fun x _ => D x = 0) ?_
    D.map_algebraMap ?_ ?_ ?_ ht
  · rintro a (rfl | ⟨i, rfl⟩)
    · exact hy
    · exact hx i
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, zero_add]
  · intro a _ ha
    rw [D.leibniz_inv, ha, smul_zero]
  · intro a b _ _ ha hb
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

lemma fin (w : World k K) : FiniteDimensional K (Derivation ℚ K K) := by
  refine FiniteDimensional.of_injective (LinearMap.pi fun i => row (w.X i)) ?_
  intro D D' h
  refine sub_eq_zero.mp (sep w _ fun i => ?_)
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun h i)

lemma chooseRows (w : World k K) [FiniteDimensional K (Derivation ℚ K K)] :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K (Derivation ℚ K K))
      (p : ι → Option (Fin k)), ∀ i D, b.repr D i = row (w.X (p i)) D := by
  classical
  let f := fun i => row (w.X i)
  have hs : Submodule.span K (Set.range f) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro l hl
    obtain ⟨D, rfl⟩ := (Module.evalEquiv K (Derivation ℚ K K)).surjective l
    have hz : D = 0 := sep w D fun i =>
      (Submodule.mem_dualAnnihilator _).mp hl _ (Submodule.subset_span (Set.mem_range_self i))
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨s, p, hp, hspan, hi⟩ := exists_linearIndependent' K f
  let _ := Fintype.ofInjective p hp
  let c := Basis.mk hi (by rw [hspan, hs])
  let b := c.dualBasis.map (Module.evalEquiv K (Derivation ℚ K K)).symm
  refine ⟨s, inferInstance, b, p, fun i D => ?_⟩
  simp [b, Basis.map_repr, c, f]

omit [CharZero K] in
lemma oneRow {M ι : Type} [AddCommGroup M] [Module K M] [Fintype ι]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (q : UltrametricSeminorm v M) (b : Basis ι K M)
    (h : ∀ i x, v (b.repr x i) ≤ q x)
    (f : Dual K M) (hf : ∀ x, v (f x) ≤ q x) (j : ι) :
    v (f (b j)) ≤ q.det b := by
  classical
  let g : ι → Dual K M := fun i => if i = j then f else b.dualBasis i
  have hg (i x) : v (g i x) ≤ (fun _ : ι => (1 : ℝ)) i * q x := by
    rw [one_mul]
    dsimp only [g]
    split
    · exact hf x
    · rw [Basis.dualBasis_apply]
      exact h i x
  have hd := q.det_bound hv g _ (by intro; exact zero_le_one) hg b
  let c : ι → K := fun i => f (b i)
  have hm : (Matrix.of fun i k => g i (b k)) =
      (1 : Matrix ι ι K).updateRow j (∑ i, c i • (1 : Matrix ι ι K) i) := by
    ext i k
    rw [Matrix.of_apply, Matrix.updateRow_apply]
    by_cases hij : i = j
    · simp [g, hij, Finset.sum_apply, Matrix.one_apply, c]
    · simp only [g, ite_eq_right hij, Basis.dualBasis_apply, Basis.repr_self,
        Finsupp.single_apply, Matrix.one_apply]
      simp [eq_comm]
  rw [hm, Matrix.det_updateRow_sum] at hd
  simpa [c] using hd

omit [CharZero K] in
lemma detOne {M ι : Type} [AddCommGroup M] [Module K M] [Fintype ι]
    [FiniteDimensional K M] {G : GloballyValuedField K V}
    {q : AdelicMetric G M} (b : Basis ι K M)
    (h : ∀ᵐ v ∂G.μ, ∀ i x, G.abs v (b.repr x i) ≤ q v x)
    (hm : q.Good) (hav : ∫ v, Real.log ((q v).det b) ∂G.μ ≤ 0) :
    ∀ᵐ v ∂G.μ, (q v).det b = 1 := by
  have hd : ∀ᵐ v ∂G.μ, 1 ≤ (q v).det b := by
    filter_upwards [h] with v hv
    simpa using (q v).det_lower (G.nonarch v) b (fun _ => 1) (fun _ => zero_le_one)
      (fun i x => by simpa using hv i x)
  have hn : 0 ≤ᵐ[G.μ] fun v => Real.log ((q v).det b) :=
    hd.mono fun v hv => Real.log_nonneg hv
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (hm.integrable_det b)).mp
    (le_antisymm hav (integral_nonneg_of_ae hn))
  filter_upwards [hd, he] with v hv he'
  change Real.log ((q v).det b) = 0 at he'
  rcases Real.log_eq_zero.mp he' with hh | hh | hh <;> linarith

theorem bound [Countable K] (w : World k K) (E : Euler w)
    (G : GloballyValuedField K V) (τ : V → ℝ)
    (hu : ∀ v i, τ v = 0 ∨ G.abs v (w.X i) = 1)
    (hs : G.Steps τ) (hj : G.LogJac ℚ τ) :
    ∀ᵐ v ∂G.μ, ∀ z, G.abs v z ≤ 1 → G.abs v (E.D z) ≤ 1 := by
  classical
  let _ := fin w
  obtain ⟨ι, inst, b, p, hb⟩ := chooseRows w
  let _ := inst
  have ht : TangentBound := tangentBound_of_transfer dlogIsometry
    (foliationTransfer (slopeInequality InvariantTheory.tensorPrinciple))
  have hr' : ∀ᵐ v ∂G.μ, ∀ x : ℚ, G.abs v (algebraMap ℚ K x) ≤ 1 :=
    G.ae_rat.mono fun v hv x => abs_rat_le_one G hv x
  obtain ⟨m, hm, hm0, hball⟩ := ht K V ℚ G τ hr' hs hj
  have hp : ∀ᵐ v ∂G.μ, ∀ i D, G.abs v (b.repr D i) ≤ m v D := by
    filter_upwards [hball] with v hv i D
    rw [hb]
    exact (hv.2 D _).mp le_rfl (w.X (p i)) (hu v _)
  have he := detOne b hp hm (integral_log_det_le_zero hm hm0 b)
  filter_upwards [he, hp, hball, G.ae_rat] with v he' hp' hv hr z hz
  refine (abs_der_le_of_le_one G hv.2 E.D hz).trans ?_
  have h1 (i) : m v (b i) ≤ 1 := by
    apply (hv.2 _ _).mpr
    intro x hx
    have h2 (D) : G.abs v (row x D) ≤ m v D := (hv.2 D _).mp le_rfl x hx
    exact (oneRow (G.nonarch v) (m v) b hp' (row x) h2 i).trans he'.le
  rw [← b.sum_repr E.D]
  apply (m v).sum_le zero_le_one
  intro i _
  rw [(m v).smul, hb]
  have h3 : row (w.X (p i)) E.D = (E.a (p i) : K) := by
    change E.D _ / _ = _
    rw [E.act, mul_div_cancel_right₀ _ (w.xne _)]
  rw [h3]
  exact (mul_le_of_le_one_left ((m v).nonneg _) (abs_rat_le_one G hr _)).trans (h1 i)

abbrev power (w : World k K) (i : Option (Fin k)) (t : ℕ) : ℚ := 2 ^ w.e i t

def φ (w : World k K) : K →+* Ultrafield w.u (fun _ => ℚ) :=
  (Ultrafield.germEquiv w.u ℚ).symm.toRingHom.comp w.emb

lemma xRep (w : World k K) (i : Option (Fin k)) :
    Ultrafield.mk (power w i) = φ w (w.X i) := by
  change _ = (Ultrafield.germEquiv w.u ℚ).symm (w.emb _)
  rw [w.repX, Ultrafield.germEquiv_symm_coe]

lemma yRep (w : World k K) : Ultrafield.mk (fun t => (w.n t : ℚ)) = φ w w.y := by
  change _ = (Ultrafield.germEquiv w.u ℚ).symm (w.emb _)
  rw [w.repY, Ultrafield.germEquiv_symm_coe]

lemma nBounds (w : World k K) (t : ℕ) : 0 < w.n t ∧ w.n t ≤ 2 ^ w.N t := by
  obtain ⟨h₁,h₂⟩ := w.size t
  constructor
  · by_contra! hn
    have h : 0 < 2 ^ w.N t := by positivity
    simp [Nat.eq_zero_of_le_zero hn] at h₂
  · exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h₁.le

abbrev Lim (w : World k K) := ArithmeticLimit w.u (fun i => (w.N i : ℝ)) (fun _ => ℚ) (φ w)

theorem makeLim [Countable K] (w : World k K) : ∃ L : Lim w, L.Jacobian := by
  apply Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian w.u
    (fun t => (w.N t : ℝ)) (fun _ => ℚ) (φ w) w.big
  intro x
  let B : Subfield (Ultrafield w.u (fun _ => ℚ)) := Ultrafield.bddHeight w.big
  suffices φ w x ∈ B from Ultrafield.mem_bddHeight.mp this
  have ht : x ∈ IntermediateField.adjoin ℚ (insert w.y (Set.range w.X)) := by
    rw [w.gen]
    exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction ℚ (motive := fun x _ => φ w x ∈ B)
    ?_ ?_ ?_ ?_ ?_ ht
  · rintro a (rfl | ⟨i, rfl⟩)
    · rw [← yRep]
      apply Ultrafield.mk_mem_bddHeight.mpr
      refine ⟨Real.log 2, Eventually.of_forall fun t => ?_⟩
      have he := height_intCast ℚ (w.n t : ℤ)
      rw [Int.cast_natCast, Int.norm_natCast] at he
      rw [he, max_eq_right (show 1 ≤ (w.n t : ℝ) by exact_mod_cast (nBounds w t).1),
        mul_comm, ← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast (nBounds w t).1)
        (by exact_mod_cast (nBounds w t).2)
    · rw [← xRep]
      apply Ultrafield.mk_mem_bddHeight.mpr
      refine ⟨height (2 : ℚ), Eventually.of_forall fun t => ?_⟩
      rw [power, height_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast w.ele i t) (height_nonneg _)
  · intro x
    rw [eq_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem B _
  · intro a b _ _ ha hb
    rw [map_add]
    exact B.add_mem ha hb
  · intro a _ ha
    rw [map_inv₀]
    exact B.inv_mem ha
  · intro a b _ _ ha hb
    rw [map_mul]
    exact B.mul_mem ha hb

open Real

lemma finiteNat (v : FinPlace ℚ) (n : ℕ) : v.abv (n : ℚ) ≤ 1 := by
  simpa using v.abv_le_one (n : NumberField.RingOfIntegers ℚ)

lemma atInfinity (v : NumberField.InfinitePlace ℚ) (n : ℕ) :
    (Place.inf v).abv (n : ℚ) = (n : ℝ) := v.map_natCast n

lemma atTwo (v : Place ℚ) :
    v.abv 2 = 1 ∨ ArithmeticLimit.step v ≤ |log (v.abv 2)| := by
  cases v with
  | inf v => exact Or.inr (abs_nonneg _)
  | fin v =>
    rw [Place.abv_fin]
    by_cases h : v.resPrime.val = 2
    · right
      have hh := v.abv_resPrime
      rw [h, Nat.cast_ofNat, Nat.cast_ofNat] at hh
      change log (v.resPrime.val : ℝ) ≤ _
      rw [hh, h, Nat.cast_ofNat, log_inv, abs_neg]
      apply le_abs_self
    · left
      have huv (n : ℕ) (hn : n.Prime) (hh : v.resPrime.val ≠ n) :
          v.abv (n : ℚ) = 1 := by
        simpa using (v.abv_eq_one_iff (n : NumberField.RingOfIntegers ℚ)).mpr
          (mt (v.prime_mem_iff n hn).mp hh)
      simpa using huv 2 Nat.prime_two h

lemma weightPow (n : ℕ) :
    (∑ᶠ v : Place ℚ, v.weight * max (log (v.abv (2 ^ n))) 0) = n * log 2 := by
  classical
  have e (v : Place ℚ) : v.weight * max (log (v.abv (2 ^ n))) 0 =
      (if v.base = none then v.weight else 0) * (n * log 2) := by
    rw [map_pow, log_pow]
    cases v with
    | inf v =>
      have ha : (Place.inf v).abv 2 = 2 := by simpa using atInfinity v 2
      rw [ha, max_eq_left (mul_nonneg (Nat.cast_nonneg n) (log_nonneg (by norm_num)))]
      simp
    | fin v =>
      have hb : (Place.fin v).abv 2 ≤ 1 := by simpa using finiteNat v 2
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
        (log_nonpos ((Place.fin v).abv.nonneg _) hb))]
      simp
  simp_rw [e]
  rw [← finsum_mul, Place.sum_weight_base, one_mul]

lemma twoLimit (w : World k K) (L : Lim w) (v : L.V) :
    Tendsto (fun z => log (z.2.abv (2 : ℚ)) / L.scl z) (L.spot v) (𝓝 0) := by
  have r : Ultrafield.mk (fun _ => (2 : ℚ)) = φ w (2 : K) := by
    rw [map_ofNat]
    rfl
  have h2 := L.val_lim v r
  have ht : L.G.abs v 2 = 1 := by simpa using L.trivial_nat v 2 (by decide)
  rwa [ht, log_one] at h2

lemma unit (w : World k K) (L : Lim w) (v : L.V) (i : Option (Fin k)) :
    L.τ v = 0 ∨ L.G.abs v (w.X i) = 1 := by
  by_cases h : L.τ v = 0
  · exact Or.inl h
  right
  have hτ := (L.τ_lim v).resolve_right fun a => h a.1
  have hτp := (L.τ_nonneg v).lt_of_ne (Ne.symm h)
  have h2 := (twoLimit w L v).abs
  rw [abs_zero] at h2
  have hu : ∀ᶠ z : (Σ _ : ℕ, Place ℚ) in L.spot v, z.2.abv 2 = 1 := by
    filter_upwards [h2.eventually_lt hτ hτp] with z hz
    exact (atTwo z.2).resolve_right fun he => by
      rw [abs_div, abs_of_pos (L.scl_pos z)] at hz
      exact (not_le_of_gt hz) (div_le_div_of_nonneg_right he (L.scl_pos z).le)
  have hlim := L.val_lim v (xRep w i)
  have hn : log (L.G.abs v (w.X i)) = 0 := by
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hu] with z hz
    simp [power, hz]
  apply log_injOn_pos (L.G.abs v |>.pos (w.xne i)) (show (0:ℝ) < 1 by norm_num)
  exact hn.trans log_one.symm

lemma archBound (w : World k K) (v : Place ℚ) (t : ℕ) :
    log (v.abv (power w none t)) ≤
      |log (v.abv 2)| + 2 * max (log (v.abv (w.n t))) 0 := by
  rw [power, w.top, map_pow, log_pow]
  cases v with
  | fin v =>
    have hn : (Place.fin v).abv 2 ≤ 1 := by simpa using finiteNat v 2
    apply le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (log_nonpos ((Place.fin v).abv.nonneg _) hn))
    positivity
  | inf v =>
    have ha : (Place.inf v).abv 2 = 2 := by simpa using atInfinity v 2
    have hn : 0 < (w.n t : ℝ) := by exact_mod_cast (nBounds w t).1
    have h : (2 : ℝ) ^ w.N t ≤ 2 * (w.n t : ℝ) ^ 2 := by exact_mod_cast (w.size t).2
    have hl := log_le_log (by positivity) h
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow, Nat.cast_ofNat] at hl
    rw [atInfinity, ha]
    exact hl.trans (add_le_add (le_abs_self _)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))

lemma topBound (w : World k K) (L : Lim w) (v : L.V) :
    log (L.G.abs v (w.X none)) ≤ 2 * max (log (L.G.abs v w.y)) 0 := by
  have ht := L.val_lim v (xRep w none)
  have hy := L.val_lim v (yRep w)
  have h2 := (twoLimit w L v).abs
  have hb := h2.add ((hy.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul 2)
  rw [abs_zero, zero_add] at hb
  refine le_of_tendsto_of_tendsto ht hb (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [abs_div, abs_of_pos (L.scl_pos z),
    ← zero_div (L.scl z), max_div_div_right (L.scl_pos z).le,
    ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (archBound w z.2 z.1) (L.scl_pos z).le

lemma logRate (w : World k K) (L : Lim w) (v : L.V) (i : Option (Fin k)) :
    log (L.G.abs v (w.X i)) = w.rate i * log (L.G.abs v (w.X none)) := by
  have h := (w.lim i).comp (L.proj v)
  have ht := L.val_lim v (xRep w none)
  refine tendsto_nhds_unique (L.val_lim v (xRep w i)) ((h.mul ht).congr' ?_)
  filter_upwards [(w.big.comp (L.proj v)).eventually (eventually_gt_atTop 0)] with z hz
  change 0 < (w.N z.1 : ℝ) at hz
  dsimp only [Function.comp_apply, power]
  rw [w.top, map_pow, map_pow, log_pow, log_pow]
  field_simp

theorem large (w : World k K) (L : Lim w) :
    ¬ ∀ᵐ v ∂L.G.μ, L.G.abs v w.y ≤ 1 := by
  intro h
  let c : (Σ _ : ℕ, Place ℚ) → ℝ := fun z => max (log (z.2.abv (power w none z.1))) 0
  have hc : ArithmeticLimit.Controlled w.u L.ρ c := by
    obtain ⟨C, hC, hB⟩ := L.ctrl (xRep w none)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hB] with t ht v
    dsimp only [c]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (ht v)
  obtain ⟨g, _, hg, hg'⟩ := L.integral hc
  have hz : g =ᵐ[L.G.μ] 0 := by
    filter_upwards [h] with v hv
    have ht := (L.val_lim v (xRep w none)).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hn : log (L.G.abs v (w.X none)) ≤ 0 := by
      have he := topBound w L v
      rw [max_eq_right (log_nonpos ((L.G.abs v).nonneg _) hv), mul_zero] at he
      exact he
    rw [max_eq_right hn] at ht
    refine tendsto_nhds_unique (hg v) (ht.congr' (Eventually.of_forall fun z => ?_))
    dsimp only [c]
    rw [← zero_div (L.scl z), max_div_div_right (L.scl_pos z).le, zero_div]
  rw [integral_congr_ae hz, Pi.zero_def, integral_zero] at hg'
  have h2 : log 2 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hg'
    filter_upwards [w.big.eventually (eventually_gt_atTop 0)] with t ht
    dsimp only [c, power]
    rw [w.top, weightPow]
    exact (mul_div_cancel_left₀ _ ht.ne').symm
  exact (log_pos (by norm_num : (1 : ℝ) < 2)).ne' h2

lemma derivative [Countable K] (w : World k K) (E : Euler w) (L : Lim w) (hj : L.Jacobian) :
    ∀ᵐ v ∂L.G.μ, ∀ z, L.G.abs v z ≤ 1 → L.G.abs v (E.D z) ≤ 1 := by
  have hr : ArithmeticLimit.RationalImage w.u (φ w) (RingHom.id K) := by
    intro x
    refine ⟨(φ w x).rep, ?_⟩
    simp
  obtain ⟨hs, hj'⟩ := hj _ hr
  exact bound w E (ArithmeticLimit.restrict L.G (RingHom.id K)) L.τ (unit w L) hs hj'

lemma margin (w : World k K) (E : Euler w) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, E.a i ≠ 1 → δ ≤ 1 - w.rate i := by
  let f : Option (Fin k) → ℝ := fun i => if E.a i = 1 then 1 else 1 - w.rate i
  have hf (i) : 0 < f i := by
    dsimp only [f]
    split
    · exact zero_lt_one
    · rename_i h
      exact sub_pos.mpr ((w.range_rate i).2.lt_of_ne (mt (E.same i) h))
  obtain ⟨i, hi⟩ := Finite.exists_min f
  refine ⟨f i, hf i, ?_, fun j hj => ?_⟩
  · simpa [f, E.top] using hi none
  · simpa [f, hj] using hi j

lemma shrink (w : World k K) (E : Euler w) (L : Lim w) (v : L.V)
    {δ : ℝ} (hd : δ ≤ 1) (hm : ∀ i, E.a i ≠ 1 → δ ≤ 1 - w.rate i)
    (hy : 1 < L.G.abs v w.y) {z : K}
    (hz : z = 1 ∨ ∃ i : Fin k, E.a (some i) ≠ 1 ∧ z = w.X (some i)) :
    L.G.abs v (z / w.y ^ 2) ≤ exp (-δ * log (L.G.abs v w.y)) := by
  have hp := log_pos hy
  have hz0 : z ≠ 0 := by
    rcases hz with rfl | ⟨i, _, rfl⟩
    · exact one_ne_zero
    · exact w.xne _
  have hh : log (L.G.abs v z) ≤ (2 - δ) * log (L.G.abs v w.y) := by
    rcases hz with rfl | ⟨i, h, rfl⟩
    · rw [map_one, log_one]
      exact mul_nonneg (by linarith) hp.le
    · rw [logRate]
      have he := topBound w L v
      rw [max_eq_left hp.le] at he
      have hn := (w.range_rate (some i)).1
      have hu := (w.range_rate (some i)).2
      refine (mul_le_mul_of_nonneg_left he hn).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [hm _ h]) hp.le
  have ha := (L.G.abs v).pos hz0
  have hb := (L.G.abs v).pos w.yne
  rw [map_div₀, map_pow, ← log_le_iff_le_exp (div_pos ha (pow_pos hb _)),
    log_div ha.ne' (pow_pos hb _).ne', log_pow, Nat.cast_ofNat]
  linarith

lemma decay (w : World k K) (E : Euler w) (L : Lim w) (v : L.V)
    {δ : ℝ} (hd0 : 0 < δ) (hd : δ ≤ 1)
    (hm : ∀ i, E.a i ≠ 1 → δ ≤ 1 - w.rate i)
    (hy : 1 < L.G.abs v w.y) (hr : ∀ q : ℚ, q ≠ 0 → L.G.abs v (q : K) = 1)
    {r : ℕ} {z : K} (hz : Tiny w E r z) :
    L.G.abs v z ≤ exp ((1 - r * δ) * log (L.G.abs v w.y)) := by
  have hp := log_pos hy
  induction hz with
  | base => simp [exp_log ((L.G.abs v).pos w.yne)]
  | zero r => rw [map_zero]; exact (exp_pos _).le
  | plus h₁ h₂ ih₁ ih₂ =>
    exact (L.G.nonarch v _ _).trans (max_le ih₁ ih₂)
  | scale c h ih =>
    rw [map_mul]
    exact (mul_le_of_le_one_left ((L.G.abs v).nonneg _) (abs_rat_le_one L.G hr c)).trans ih
  | more h ih =>
    refine ih.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hp.le))
    push_cast
    linarith
  | @step r x z hx hz ih =>
    rw [map_mul]
    refine (mul_le_mul ih (shrink w E L v hd hm hy hz) ((L.G.abs v).nonneg _)
      (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    push_cast
    exact le_of_eq (by ring)

lemma vanish (w : World k K) (E : Euler w) (L : Lim w)
    {δ : ℝ} (hd0 : 0 < δ) (hd : δ ≤ 1)
    (hm : ∀ i, E.a i ≠ 1 → δ ≤ 1 - w.rate i)
    {m : ℕ} (hbig : 1 < m * δ) (z : K)
    (hb : ∀ᵐ v ∂L.G.μ, L.G.abs v w.y ≤ 1 → L.G.abs v z ≤ 1) (ht : Tiny w E m z) :
    z = 0 := by
  by_contra hne
  have hl : ∀ᵐ v ∂L.G.μ, 1 < L.G.abs v w.y → L.G.abs v z < 1 := by
    filter_upwards [L.G.ae_rat] with v hr hy
    apply lt_of_le_of_lt (decay w E L v hd0 hd hm hy hr ht)
    exact exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hbig) (log_pos hy))
  have hl' : 0 ≤ᵐ[L.G.μ] (fun v => -log (L.G.abs v z)) := by
    filter_upwards [hb, hl] with v hb' hl'
    apply neg_nonneg.mpr
    apply log_nonpos ((L.G.abs v).nonneg _)
    rcases le_or_gt (L.G.abs v w.y) 1 with h | h
    · exact hb' h
    · exact (hl' h).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hl' (L.G.integrable z).neg).mp
    (by rw [integral_neg, L.G.prod_eq, neg_zero])
  apply large w L
  filter_upwards [hl, hz] with v hv he
  by_contra! h
  exact (neg_pos.mpr (log_neg ((L.G.abs v).pos hne) (hv h))).ne' he

end Metric
end

theorem forceDescent {k : ℕ} {K : Type} [Field K] [CharZero K] [Countable K]
    (w : World k K) (E : Euler w) : Descent w E := by
  obtain ⟨L, hj⟩ := Metric.makeLim w
  obtain ⟨δ, hd0, hd, hm⟩ := Metric.margin w E
  obtain ⟨m, hbig⟩ := exists_nat_gt (1 / δ)
  refine ⟨fun z => ∀ᵐ v ∂L.G.μ, L.G.abs v w.y ≤ 1 → L.G.abs v z ≤ 1, m,
    Eventually.of_forall fun _ h => h, ?_,
    Metric.vanish w E L hd0 hd hm ((div_lt_iff₀ hd0).mp hbig)⟩
  intro z hz c
  filter_upwards [hz, Metric.derivative w E L hj, L.G.ae_rat] with v hv hder hr hy
  refine (abs_sub_le_max L.G v _ _).trans (max_le (hder z (hv hy)) ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left ((L.G.abs v).nonneg _) (abs_rat_le_one L.G hr c)).trans (hv hy)

end ZeroDigits
-- END metric

namespace ZeroDigits
theorem growth (x : ℕ) : ∃ i : ℕ, ∀ n > i, x < (Nat.digits 2 (n ^ 2)).count 0 := by
  by_contra! h
  obtain ⟨k, K, f, c, count, ⟨w⟩⟩ := makeWorld x h
  let := f
  let := c
  let := count
  obtain ⟨E⟩ := makeEuler w
  exact noDescent w E (forceDescent w E)
end ZeroDigits

theorem Conjectures.Oeis.A214560GoalMain : (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      if n = 0 then 1 else (Nat.digits 2 (n ^ 2)).count 0
    ∀ x : ℕ, ∃ i : ℕ, ∀ n > i, x < a n) := by
  intro a x
  obtain ⟨i, hi⟩ := ZeroDigits.growth x
  refine ⟨i, fun n hn => ?_⟩
  dsimp only [a]
  rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))]
  exact hi n hn
