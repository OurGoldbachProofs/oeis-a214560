import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part035Cost
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
section

/-!
# Pushforward and expansion identities
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]

theorem push_add [Finite X] (f : X → Y) (T U : X → K) :
    push f (T + U) = push f T + push f U := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [Pi.add_apply, push_apply_filter, Finset.sum_add_distrib]

theorem push_sum {I : Type*} [Finite X] (f : X → Y) (s : Finset I) (T : I → X → K) :
    push f (∑ i ∈ s, T i) = ∑ i ∈ s, push f (T i) :=
  map_sum (⟨⟨_, push_zero f⟩, push_add f⟩ : _ →+ _) T s

theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]

theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem push_snd [Fintype X] [Finite Y] (T : X × Y → K) (y : Y) :
    push Prod.snd T y = ∑ x, T (x, y) := by
  classical
  let := Fintype.ofFinite Y
  rw [push_apply, Fintype.sum_prod_type]
  simp

theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]

end

section
variable [CommSemiring K]

theorem push_smul [Finite X] (f : X → Y) (c : K) (T : X → K) :
    push f (c • T) = c • push f T :=
  push_hom (AddMonoidHom.mulLeft c) f T

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]

theorem push_tpi {I : Type} [Fintype I] {A B : I → Type} [∀ i, Finite (A i)]
    (f : ∀ i, A i → B i) (T : ∀ i, A i → K) :
    push (fun x i => f i (x i)) (tpi T) = tpi (fun i => push (f i) (T i)) := by
  classical
  let (i : I) := Fintype.ofFinite (A i)
  funext y
  simp only [push_apply, tpi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, f i (x i) = y i
  · simp [h]
  · rw [ite_eq_right (fun e => h (congrFun e))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end

/-! ## Expansion -/

variable {S : Type}

theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)

@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  apply View.ext; intros; simp

@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩

section
variable [AddCommMonoid K]

@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _

theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x

theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero

theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h

theorem expand_apply_ne_zero (V : View S X) {T : X → K} {y : V.Space}
    (h : V.expand T y ≠ 0) : ∃ x, V.encode x = y ∧ T x ≠ 0 :=
  push_apply_ne_zero h

variable [Finite X]

theorem expand_add (V : View S X) (T U : X → K) :
    V.expand (T + U) = V.expand T + V.expand U :=
  push_add ..

theorem expand_sum (V : View S X) {I : Type*} (s : Finset I) (T : I → X → K) :
    V.expand (∑ i ∈ s, T i) = ∑ i ∈ s, V.expand (T i) :=
  push_sum ..

theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..

end

theorem expand_smul [CommSemiring K] [Finite X] (V : View S X) (c : K) (T : X → K) :
    V.expand (c • T) = c • V.expand T :=
  push_smul ..

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Restrictions
section

/-!
# Restriction calculus on views

In particular the key principle: presenting a tensor via a comap
view is equivalent to pushing the coefficients forward via fiber
sums. Consequently instead of working on the canonical expansion,
one may use *any* expansion on a layout inducing the same local
relations, with the same push-forward recipe.

We work first at the level of restrictions with local kernels over a
specified subring. This is useful throughout, including to exhibit
algebraic degenerations over a field extension. Reindexings,
duplications etc. work over any subring, thus also give price
inequalities for any of our prices.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y Z K : Type} [CommRing K]

/-- Apply a kernel that may depend on the input summand, provided
it uses only the corresponding local information. -/
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm

/-- Present a tensor on one layout or another. If the first layout
can locally decode the second, the second expansion is a local image. -/
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y Z K : Type} [CommRing K]

section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}

/-- Any realization restricts to the canonical one. -/
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem IRes.trans {T : X → K} {U : Y → K} {P : View S Z} {u : Z → K}
    (h : V.IRes R T W U) (k : W.IRes R U P u) : V.IRes R T P u :=
  Layout.IRes.trans h k

/-- Forget information. -/
theorem ires_mono (R : Subring K) (T : X → K) {V' : View S X} (h : V' ≤ V) :
    V.IRes R T V' T :=
  ires_of_expand R T V'.layout V'.encode (by rwa [comap_encode])

theorem ires_refl (R : Subring K) (V : View S X) (T : X → K) : V.IRes R T V T :=
  ires_mono R T le_rfl

/-- Group terms according to an arbitrary function. -/
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

/-- Reindex summands. -/
theorem ires_equiv (R : Subring K) {T : X → K} {U : Y → K}
    (e : X ≃ Y) (h : W.comap e ≤ V) (hT : ∀ x, U (e x) = T x) :
    V.IRes R T W U := by
  have hU : U = push e T := by simp [← funext hT, push_equiv, Function.comp_def]
  rw [hU]
  exact ires_push R T e h

/-- Scale summands locally. -/
theorem ires_mul (T : X → K) {m : X → R} (hm : V.Pure m) :
    V.IRes R T V (fun x => T x * m x) := by
  classical
  let := Fintype.ofFinite X
  apply Layout.ires_push_kernel
    (k := fun p => m p.1 * if V.encode p.1 = p.2 then 1 else 0)
  · rw [comap_encode]
    exact (hm.pull le_sup_left).mul (pure_eq V.layout.separates_view
      (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1) le_sup_right)
  · intro z
    rw [expand, push_apply]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : V.encode x = z <;> simp [hx]

/-- Rename or merge sites. -/
theorem IRes.map {T : X → K} {U : Y → K} {S' : Type}
    (h : V.IRes R T W U) (p : S → S') :
    (V.map p).IRes R T (W.map p) U :=
  Layout.IRes.trans
    (ires_of_expand R T (V.layout.map p) V.encode
      (by rw [Layout.view_map, comap_map, comap_encode]))
    ((Layout.IRes.map h p).trans
      (ires_to_expand R U (W.layout.map p) W.encode
        (by rw [Layout.view_map, comap_map, comap_encode])))

end

/-- Extend each summand by local outputs indexed in layout L, retaining
the original view. The kernel must be pure (over the subring). -/
theorem ires_append [Finite X] [Finite Y] {R : Subring K} {V : View S X}
    (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    V.IRes R T (V.prod L.view) (fun p => T p.1 * k p) := by
  classical
  let := Fintype.ofFinite X
  let M := V.layout.prod L
  let g := Prod.map V.encode (id : Y → Y)
  have hg : M.view.comap g = V.prod L.view := by
    apply View.ext; intros
    simp [M, g]
  refine Layout.IRes.trans ?_ (ires_to_expand R _ M g hg.ge)
  apply Layout.ires_push_kernel
    (k := fun p => k (p.1, p.2.2) * if V.encode p.1 = p.2.1 then 1 else 0)
  · rw [comap_encode]
    apply Pure.mul
    · exact hk.pull (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    · exact pure_eq V.layout.separates_view
        (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1)
        (fun _ _ _ h => h.2.1)
  · rintro ⟨x, y⟩
    rw [push_prod_left, push_apply]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : V.encode a = x <;> simp [ha]

/-- A kernel as in `ires_append`, followed by a deterministic
change of label. -/
theorem ires_kernel_image [Fintype X] [Finite Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : W.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    V.IRes R T (W.prod L.view) U := by
  have e : U = push (Prod.map f id) (fun p => T p.1 * k p) := by
    funext ⟨y, z⟩
    rw [push_prod_left, push_apply_filter]
    exact h y z
  rw [e]
  exact (ires_append T hk).trans (ires_push R _ _ (prod_mono hf le_rfl))

/-- Kernel comparison for a mixed system with some labels preserved. -/
theorem ires_kernel [Finite X] [Fintype Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).IRes R T (V.prod L.view) U := by
  classical
  let := Fintype.ofFinite X
  apply ires_kernel_image (f := Prod.fst) (k := fun p => k (p.1.1, p.1.2, p.2))
    le_sup_left (hk.pull (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩))
  intro x z
  rw [← push_apply_filter Prod.fst _ x, push_fst]
  exact h x z

/-- At a center, pull back the coefficients nondeterministically
along *any* map of labels, summing unrestrictedly over the preimages.
(For genuine holds outside the center, local data may only be forgotten.) -/
theorem ires_center_comap [Zero S] [Finite X] [Finite Y] (R : Subring K)
    (V : View S X) (f : Y → X) (T : X → K) :
    V.center.IRes R T (V.comap f).center (T ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  let k (p : X × Y) : R := if f p.2 = p.1 then 1 else 0
  have hk : (V.center.prod (Layout.atom 0 Y).view).Pure k := by
    apply Has.pure (s := 0)
    intro p q h
    exact congrArg k (Prod.ext (h.1.2 rfl) (h.2 rfl))
  apply (ires_append T hk).trans
  have e : (fun p => T p.1 * k p) = push (fun y => (f y, y)) (T ∘ f) := by
    funext ⟨x, y⟩
    rw [push_apply, Finset.sum_eq_single y]
    · by_cases h : f y = x <;> simp [k, h]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]
  exact ires_of_push R _ _ fun _ _ _ h => ⟨h.1.1, h.2⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}

theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl

theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl

theorem ires_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.IRes R T M.view U ↔ L.IRes R T M U := by
  unfold View.IRes
  exact ⟨fun h => (ires_expand ..).trans (h.trans (ires_of_expansion ..)),
         fun h => (ires_of_expansion ..).trans (h.trans (ires_expand ..))⟩

theorem res_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.Res T M.view U ↔ L.Res T M U :=
  ires_view_iff.trans ires_top

end OAI.NumberTheory.Transcendence.Tensor.Layout

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
section

/-!
# Pricing views

Restriction, reindexing, products, expansion, and basic values.

The restrictions here use kernels pure over a subring.
For a mixed classical/tensor system one may append outputs of a
pure kernel into layout-indexed labels; see `Price.cost_append`,
`Price.cost_kernel`. One may group arbitrarily many assignments
via a local function and add their coefficients; see
`Price.cost_push`. The case of perfect local coding in both
directions becomes simply `Price.cost_comap`. These operations
combine to avoid explicit manipulations with layouts and local
linear maps.

For converting to/from the bare `Price` API:
* Represent a layout-based tensor as a view: `Price.cost_view`.
* Represent a view on any layout via padding: `Price.cost_realize`.
* Collapse or change sites and pad at once: `Price.cost_map`.
* The latter also gives a fixed tensor to vary with site placement.

All apply directly to thermal or cold prices; many also work
for prices on abstract sites.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace FlexPrice

theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he

theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)

end FlexPrice

namespace Price

open View

variable (p : Price W v)

/-! ## Basic reindexing -/

section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}

theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h

theorem cost_le_of_res (p : Price W (trivAV K)) {T : X → K} {U : Y → K}
    (h : V.Res T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires (fun _ _ => trivAV_le_one _) h

theorem cost_mono {V' : View S X} (h : V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_le_equiv (e : X ≃ Y) (h : V'.comap e ≤ V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_equiv _ e h hT)

theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])

theorem cost_comap_equiv (V : View S Y) (e : X ≃ Y) (T : Y → K) :
    p.cost (V.comap e) (T ∘ e) = p.cost V T :=
  p.cost_equiv e rfl (fun _ => rfl)

theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)

end

/-! ## Realizations and placement -/

section
variable [Finite X] [Finite Y]

theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))

theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]

theorem cost_map {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = p.val (V.layout.map q) (V.expand T) :=
  p.cost_realize _ V.encode (by rw [Layout.view_map, comap_map, comap_encode]) T

theorem cost_map_eq_bot {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = ⊥ ↔ V.expand T = 0 := by
  rw [cost_map, p.val_eq_bot]

end

/-! ## Kernels -/

theorem cost_mul [Finite X] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {m : X → R} (hm : V.Pure m) :
    p.cost V (fun x => T x * m x) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_mul T hm)

theorem cost_append [Finite X] [Finite Y] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    p.cost (V.prod L.view) (fun a => T a.1 * k a) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_append T hk)

theorem cost_kernel_image [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : V'.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    p.cost (V'.prod L.view) U ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_kernel_image hf hk h)

theorem cost_kernel [Finite X] [Fintype Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (V'.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    p.cost (V.prod L.view) U ≤ p.cost (V.prod V') T :=
  p.cost_le_of_ires hR (ires_kernel hk h)

/-! ## Basic values -/

section
variable [Finite X] {V : View S X}

theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot

theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)

@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero

theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T := by
  rw [cost, expand_smul, p.val_smul]
  rfl

theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T := by
  rw [← h.expand_encode T x]
  exact p.entry_le_val ..

theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x)) := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_atom s T x hx

theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _

theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) :
    0 ≤ p.cost V T :=
  p.val_nonneg V.layout h

end

/-! ## Products -/

theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by apply View.ext; intros; simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl

theorem cost_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) (T : ∀ i, A i → K) :
    p.cost (View.pi V) (tpi T) = ∑ i, p.cost (V i) (T i) := by
  have h : (Layout.pi fun i => (V i).layout).view.comap
      (fun x i => (V i).encode (x i)) = View.pi V := by apply View.ext; intros; simp
  rw [cost_realize _ _ _ h, push_tpi, p.val_tpi]
  rfl

theorem cost_tpow [Finite X] (V : View S X) (T : X → K) (n : ℕ) :
    p.cost (V.pow n) (tpow T n) = n • p.cost V T := by
  simp [View.pow, tpow, cost_tpi]

theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1

theorem cost_pi_one {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) :
    p.cost (View.pi V) 1 = ∑ i, p.cost (V i) 1 := by
  rw [← p.cost_tpi]
  congr
  ext; simp

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end
