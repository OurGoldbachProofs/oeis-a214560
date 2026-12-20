import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part048Width
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part068AmplifyPrice

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Labels
section

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/-- A local embedding, bijective on supports and sending bad indices
to bad indices. -/
structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f

def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩

/-- Pulling an amplifier back. -/
def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩

/-- A single triangle label. -/
structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

instance (t : Label) : Fintype t.A := Label.fin t
instance (t : Label) : AddCommGroup t.A := Label.add t

namespace Label
variable (t : Label)

abbrev Index := t.A × t.A × t.A

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

def tensor : t.Index → ℂ := triple t.A ℂ

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

/-- Book of triangle labels. -/
structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

instance (t : Book) : Fintype t.I := Book.fin t

namespace Book
variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

def cost : ℝ := ∑ i, (b.lab i).cost

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

/-- Representable at cost `w`. -/
def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)

namespace Representable

theorem pull {w : ℝ} (h : Representable M U w) (e : Embedding L T M U) :
    Representable L T w := by
  obtain ⟨b, rfl, ⟨d⟩⟩ := h
  exact ⟨b, rfl, ⟨e.trans d⟩⟩

theorem single (t : Label) : Representable t.layout t.tensor t.cost := by
  let a : Book := { I := Unit, lab := fun _ => t }
  refine ⟨a, by simp [cost, a], ⟨?_⟩⟩
  exact
    { f := fun x _ => x
      inj := fun _ _ h => congrFun h ()
      loc := fun _ _ _ h _ => h
      good := by simp [tensor_ne_zero, a]
      covers := fun y _ => ⟨y (), rfl⟩ }

theorem of_triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A) := by
  let := Fintype.ofFinite A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin A).addCommGroup
  exact single { A := A, x := a, y := b, z := c }

theorem of_wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  have e : dist a b = perim3 a b b := by
    rw [perim3, dist_self, dist_comm b a]
    ring
  rw [e]
  apply (of_triple a b b A).pull
  refine
    { f := fun p => (p.1, p.2, p.2)
      inj := ?_
      loc := fun _ _ _ h => ⟨h.1, h.2, h.2⟩
      good := by simp [wire, triple]
      covers := ?_ }
  · simp [Function.Injective]
  · rintro ⟨x, y, z⟩ h
    simp [triple] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(_, _), rfl⟩

theorem pi {K : Type} [Fintype K] {X : K → Type}
    {L : ∀ k, Layout Plane (X k)} {T : ∀ k, X k → ℂ} {w : K → ℝ}
    (h : ∀ k, Representable (L k) (T k) (w k)) :
    Representable (Layout.pi L) (tpi T) (∑ k, w k) := by
  choose b hw he using h
  let e := fun k => (he k).some
  let a : Book := { I := Σ k, (b k).I, lab := fun i => (b i.1).lab i.2 }
  refine ⟨a, by simp [cost, a, hw, Fintype.sum_sigma], ⟨?_⟩⟩
  refine
    { f := fun x i => (e i.1).f (x i.1) i.2
      inj := ?_
      loc := fun s _ _ hx i => (e i.1).loc s (hx i.1) i.2
      good := ?_
      covers := ?_ }
  · intro x x' hh
    exact funext fun k => (e k).inj (funext fun j => congrFun hh ⟨k, j⟩)
  · intro x
    rw [tpi_ne_zero, tensor_ne_zero]
    constructor
    · intro hx i
      have hg := ((e i.1).good _).mp (hx i.1)
      exact ((b i.1).tensor_ne_zero _).mp hg i.2
    · intro hx k
      rw [(e k).good, tensor_ne_zero]
      exact fun j => hx ⟨k, j⟩
  · intro y hy
    rw [tensor_ne_zero] at hy
    choose x hx using fun k => (e k).covers (fun j => y ⟨k, j⟩)
      (((b k).tensor_ne_zero _).mpr fun j => hy ⟨k, j⟩)
    exact ⟨x, funext fun i => congrFun (hx i.1) i.2⟩

theorem prod {p q : ℝ} (hx : Representable L T p) (hy : Representable M U q) :
    Representable (L.prod M) (tmul T U) (p + q) := by
  let A : Bool → Type := Bool.rec X Y
  let B : ∀ i, Layout Plane (A i) := Bool.rec L M
  let S : ∀ i, A i → ℂ := Bool.rec T U
  let w : Bool → ℝ := Bool.rec p q
  have h : ∀ i, Representable (B i) (S i) (w i) := Bool.rec hx hy
  have e : p + q = ∑ i, w i := by simpa [w] using add_comm p q
  rw [e]
  apply (pi h).pull
  refine
    { f := fun x => Bool.rec x.1 x.2
      inj := fun _ _ he => Prod.ext (congrFun he false) (congrFun he true)
      loc := fun _ _ _ hh => Bool.rec hh.1 hh.2
      good := ?_
      covers := fun y _ => ⟨(y false, y true), by funext i; cases i <;> rfl⟩ }
  intro x
  rw [tmul_apply, mul_ne_zero_iff, tpi_ne_zero, Bool.forall_bool]

theorem of_target {w : ℝ} (h : IsTarget L T w) : Representable L T w := by
  induction h with
  | wire => exact of_wire ..
  | triple => exact of_triple ..
  | prod _ _ ix iy => exact ix.prod iy
  | pi _ ih => exact pi ih
  | reindex _ e he hT ih =>
    exact ih.pull
      { f := e
        inj := e.injective
        loc := fun s x y => (he s x y).mp
        good := fun _ => by rw [hT]
        covers := fun y _ => e.surjective y }

end Representable

/-- Support subgroup of a book. -/
def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl

/-- Same syndrome (same coset modulo the support). -/
def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

theorem similar_of_confusable (x y : b.Index)
    (h : Confusable (fun z => b.tensor z ≠ 0) x y) : b.Similar x y := by
  rcases h with rfl | ⟨hx, hy⟩
  · simp [Similar]
  · exact b.diag.sub_mem hx hy

theorem sufficient
    (h : ∀ b : Book, Amplifies b.layout b.tensor b.Similar b.cost) :
    HasAmplifiers := by
  intro X L T w hY ε hε
  obtain ⟨b, rfl, ⟨e⟩⟩ := Representable.of_target hY
  obtain ⟨W, hW⟩ := h b hε
  refine ⟨W, ?_⟩
  filter_upwards [hW] with R ha
  exact ⟨ha.some.pull e b.similar_of_confusable⟩

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

abbrev Cell (R : ℕ) := Fin R × Fin R

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x
def v : Plane := t.z - t.y

/-- Lattice offset. -/
def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Placement in a grid. -/
def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

/-- Can extract copies of `W` from an array at placements `f`. -/
def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

/-- Running slices in parallel. -/
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]

/-- What we need of a single grid. -/
def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]

open Filter

theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)

/-- All the output wires. -/
def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))

theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e

theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm

theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
section

/-!
# Grid routing: combinatorics

We give an explicit triangular-grid protocol, as our variant
of the lattice packing and unique routing idea for shared labels
(OpenAI, *Robust Euclidean Tensor Costs and Coefficient Lower Bounds
for Arithmetic Circuits*, in particular section “Correlation with
products of shared labels” and subsection “Shared labels with a
divisible error”). Instead of the parity box and boundary flux,
we can extract straight wires directly by pairing with reflected
triangles.
Here it's convenient to use a full parallelogram, with extra
halo triangles on two sides.

In the ideal configuration there is one variable per face (up
triangle or down triangle). The paths are straight lines along
edges. The signal on a path is constrained to be the difference
“up minus down” at each step. This lets the signal travel the
whole path by purely local rules applied separately at vertices,
given access to triangle sharings.

All path signals can be chosen independently, and determine the
face variables uniquely with a pinning. We give a discrete integration
formula. The variables lie in any abelian group.

In the protocol itself the up triangles are *inputs*, so the
three legs can in fact be independent. Thus we keep a separate
variable for the path signal at each vertex. The constraints are
additive, so uniqueness on ideal configurations also gives uniqueness
when the *difference* of two inputs is ideal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Triangles and sides -/

variable {R : ℕ}

inductive Leg
  | a | b | c

inductive Side
  | h | v | d

/-- Four families of paths. -/
inductive Tag
  | h | v | upper | lower
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide

abbrev Point := ℕ × ℕ

/-- We draw the grid with vertex coordinates shifted up by one. -/
def shift (p : Point) : Point := (p.1, p.2 + 1)

/-- Corners of an up triangle: SW, SE, NE. -/
def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)

/-- Index of the down triangle meeting a side of an up triangle. -/
def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)

/-- Only include down triangles incident to an up triangle. -/
abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }

def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩

/-- Corners of a down triangle: SW, NW, NE. -/
def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)

/-- First and second endpoint (false and true) of a step on the
up triangle and on the down triangle. -/
def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a

def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a

theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl

/-! ## Paths -/

def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d

abbrev Line (R : ℕ) := Fin R × Tag

namespace Line

def side (p : Line R) := p.2.side

/-- The length-zero lower diagonal is included. -/
def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val

/-- Coordinate before the shift. -/
def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)

theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega

def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)

def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ

theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl

theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega

/-- Index within a direction. -/
def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val

theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega

end Line

def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val

theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega

/-! ## Face potentials -/

variable {A : Type}

def origin [NeZero R] : Cell R := (0, 0)

/-- Assign arbitrary signals to the paths. We can integrate them:
make each the up-minus-down difference across every step. -/
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  -- The horizontal, vertical, and diagonal families contribute
  -- separately, each with a cumulative sum.
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..

/-- Zero differences mean both potentials are constant. -/
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl

/-! ## Protocol variables -/

abbrev Tri (A : Type) := A × A × A

def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2

def diag (x : A) : Tri A := (x, x, x)

theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl

theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl

def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2

theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)

theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)

theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩

abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A

abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A

abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)

def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)

def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2

variable [AddCommGroup A] [NeZero R]

/-- Matching at a step endpoint. -/
def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))

/-- Protocol constraints. -/
def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  -- local: pinning and matching
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  -- down triangles
  (∀ d, Diagonal (a.1 d)) ∧
  -- connections
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)

namespace Valid

variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}

theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel

theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m

theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j

theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm

theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl

theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]

end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Final
section

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]

theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity

def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v

def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z

def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)

variable (o : Plane)

theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module

def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)

theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring

def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))

theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module

theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module

def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖

theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))

/-! ## Pricing the protocol -/

def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]

theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _

variable (f : Side → Plane)

theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i

theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl

theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]

theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (ite_eq_left hx).trans (ite_eq_left hx).symm
    · exact (ite_eq_right hx).trans (ite_eq_right hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d

def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)

theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))

/-- Auxiliary triangle budget, including halo. -/
def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd

def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A

theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))

theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)

/-! ## The wire length estimate -/

/-- With endpoints far away in direction ±d, the connectors
save the length traversed along d up to an arbitrarily small
error, uniformly on bounded patches. -/
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]

private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]

def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖

theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring

def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)

theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)

/-! ## Finishing -/

open Filter

theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]

theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

end Robust.Label

open Robust

/-- Amplification with separation in each support coset. -/
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid

theorem hasAmplifiers : HasAmplifiers :=
  Book.sufficient Book.amplifies

/-- The robust label obstruction follows from the block wire obstruction. -/
theorem RobustPrice.assemblyStep [BlockObstruction] : RobustPrice := by
  exact Robust.robustPrice hasAmplifiers IsTarget.tp

end OAI.NumberTheory.Transcendence.Tensor

end
end
end
