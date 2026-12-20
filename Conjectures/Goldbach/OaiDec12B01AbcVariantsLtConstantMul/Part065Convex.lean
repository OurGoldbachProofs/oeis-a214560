import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part005LogPrice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part019Defs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part031Geometry
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling
section

/-!
# Coupling motions

An abstract bootstrapping lemma used to prove simultaneous convexity of price.
For a family of cost landscapes (functions of the placements of the moving legs),
we postulate the *splitting property* (`Splits`). In one leg, with endpoints
`a` and `b`, we can pass to a new landscape `g`; it is bounded above in two ways:
by the old landscape, and by “pulling” the leg to an endpoint and paying a
fraction of a shift `c` (if endpoint `b`) or `-c` (if endpoint `a`). Either
endpoint alone suffices; the shift can be prescribed, the endpoint need not be.
Importantly, `g` is as favorable as the old landscape (up to arbitrarily small
loss) at a prescribed target point.

Coupling follows the paper at `r:jointplacement` in its general-`t` form (not only
midpoints); cf. also the two-leg proof in `Crossing`. Balance the two branches
at the target to get separate convexity. To add a moving leg to the induction,
first combine separately to get a four-corner bound. Iterate: splitting (at the
same target) halves each off-diagonal coefficient of any such universal bound,
redistributing to the diagonal. Thus the bound with synchronized endpoints follows.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open Function Filter Topology
open scoped Classical

variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}

section

/-- Between-ness at fraction `t`. -/
def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)

end

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩

variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]

include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])

include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1

include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]

include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior
section

/-!
# Exterior apparatus

Matrices of creation and contraction, with their signed commutation
identity. We also choose an exterior degree by optimizing log dimension
minus a linear functional.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
end Signs

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]

lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)

open Real in
/-- Choose exterior degree `b + 1` so the two adjacent log dimensions have the
given supporting slope. This is the exact one-sided form of the asymptotic
`r:exteriorlevel` (both upper bounds needed, neither lower bound needed).
Compare `relocation_level_bounds` in
`OAI/LinearAlgebra/SpectralBooks/Levels.lean`, also with exact upper bounds;
since here we only need these one-sided bounds with an interior shift, we
give a shorter proof via finite maximization rather than explicit floors. -/
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut
section

/-!
# The two-crossing decomposition, with bounds on both slopes

The tensor identity in the paper at `r:jointplacement`, packaged in the form needed
for both separate convexity and coupling. The two terms of the decomposition
have a cut bound (`HasCut`), one with slope `c`, the other (flipped) with slope
`-c`. See also `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing` for similar
arguments with charged cuts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]

section

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)

/-- Swap the legs of the additional wire. -/
def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)

end

variable (v : AbsoluteValue K ℝ)

lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

/-- The two terms sum to `T` times an extra wire. Each term has
an integral cut diagram; in one, the two legs of the extra wire are
swapped. -/
theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split
section

/-!
# Splitting priced landscapes, and joint placement convexity

Main result: `Price.real_between`. We establish `Splits` (see `Joint.Coupling`)
for *billable* landscapes: normalized prices attained by tensors with
fixed sites (`S`) and moving sites (`M`).

* `splits`: amplify via tensor powers, split off leg `i`, and apply
  `split_step`. Amplification absorbs the folding cost (`W s * log 2`).
* `split_step`: boundary slopes follow by the movement bound (`pull_self`);
  otherwise apply the exterior decomposition `cut`. Since folding has
  small cost on the chosen scale, one summand retains high price at the
  target placement, so furnishes the new landscape.
* `HasCut.expensive`, `HasCut.pull`: the cut bounds precisely supply both
  branches of the pull inequality on that summand. If it uses the shift
  with the given sign, we get the option of pulling the moving leg to the
  endpoint `b`; with the opposite sign we can pull to `a`. Either outcome
  suffices for coupling.
* Thus joint convexity of price follows from `Splits.joint`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical

variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}

lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]

variable {X : Type} [Finite X]

lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)

lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]

variable [DecidableEq S]

include p in
private lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a

lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      apply Layout.ext; intros; exact and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]

variable {a b : S} {c : ℝ}

lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]

variable {M : Type}
open Function

noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)

/-- A landscape realizable up to shift and scale; these are closed under splitting. -/
def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)

variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}

omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..

/-- If a branch of a cut is expensive at the target, realize the pull branch
as a billable landscape. -/
lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]

lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]

lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩

theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Joint

variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)

/-- Joint convexity along simultaneous motions with the same fraction of each distance. -/
theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => ite_eq_left hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
section

/-!
# Joint convexity and translation invariance on the plane

Consequences of the general `real_between`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)

/-- Joint placement convexity (the paper at `r:jointplacement`). -/
theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by module,
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩

lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  -- Interpolate with total collapse to translate at the limit.
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]

/-- Translation invariance. -/
theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this

theorem val_translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.val (L.map (· + z)) T = p.val L T := by
  by_cases h : T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end
