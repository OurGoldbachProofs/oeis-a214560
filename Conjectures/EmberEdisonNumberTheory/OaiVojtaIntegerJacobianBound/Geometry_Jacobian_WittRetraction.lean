import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]

private def jetIdeal (z : σ → W p s (ZMod p)) (b : ℝ) : Ideal (WP σ s (ZMod p)) :=
  { add_mem' {g h} hg hh := by
      change Jet _ _ _ _
      simpa only [add_zero] using Jet.add hg hh
    carrier := {g | Jet z b g 0}
    zero_mem' := Jet.refl _
    smul_mem' r _ hg := by
      change Jet _ _ _ _
      simpa only [smul_eq_mul, mul_zero] using Jet.mul_left hg r }

 
private lemma jet_test {z : σ → W p s (ZMod p)} {b : ℝ} {F G : (WP σ s (ZMod p))}
    (h : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x : σ → W p s T),
      (∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂) →
      waeval x F = waeval x G) : Jet z b F G := by
  let T := (WP σ s (ZMod p)) ⧸ jetIdeal z b
  let π : (WP σ s (ZMod p)) →ₐ[(ZMod p)] T := Ideal.Quotient.mkₐ (ZMod p) _
  have hπ {f g} : π f = π g ↔ Jet z b f g :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hπ.mp
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) T) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p π, algHom_eq_waeval p π G]
  exact h T _ fun g₁ g₂ hg => by rw [← algHom_eq_waeval, ← algHom_eq_waeval]; exact hπ.mpr hg

 

private def wtNat (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m

omit [Fact p.Prime] in
private lemma cast_wtNat (m : σ × Fin s →₀ ℕ) :
    (wtNat p m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt; simp [wtNat, ← weight_natCast]

private lemma scale {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (m : σ × Fin s →₀ ℕ) (a : T) (y : σ → W p s T) :
    waeval (fun i => W.teich a * y i) (monomial m (1 : (ZMod p))) =
      a ^ wtNat p m * waeval y (monomial m (1 : (ZMod p))) := by
  rw [waeval_monomial, waeval_monomial, map_one, one_mul, one_mul]
  simp only [W.slot_teich_mul, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  simp [wtNat, Finsupp.weight_apply, Finsupp.sum, mul_comm]

 
private def cut (f : (WP σ s (ZMod p))) (d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) : (WP σ s (ZMod p)) :=
  ∑ m ∈ invSupport p f, if wtNat p m ≤ ⌊b⌋₊ then
    invDeriv p m f * (d ^ (⌊b⌋₊ - wtNat p m) * waeval e (monomial m (1 : (ZMod p))))
    else 0

private lemma deg_cut {v : σ → ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {f d : (WP σ s (ZMod p))} {e : σ → W p s (WP σ s (ZMod p))} (b : ℝ) {B C : ℝ}
    (hf : Deg (scaledWt p v) B f)
    (hd : Deg (wt p) C d) (he : ∀ i, WDeg (wt p) C (e i)) :
    Deg (scaledWt p v) (B + ⌊b⌋₊ * C) (cut f d e b) := by
  refine Deg.sum fun m _ => ?_
  split
  · rename_i hm
    apply Deg.mul
    · exact (hf.invDeriv_scaled m).mono (sub_le_self _
        (weight_nonneg (scaledWt_nonneg p hv0) m))
    apply Deg.mono_weight (w := wt p) (h := fun i =>
      mul_le_of_le_one_left (wt_nonneg p _) (hv1 i.1))
    have hmono : Deg (scaledWt p (fun _ => C)) (C * wtNat p m) (monomial m (1 : (ZMod p))) :=
      Deg.monomial (by rw [cast_wtNat, ← weight_smul]; exact le_rfl)
    refine ((hd.pow _).mul (hmono.waeval_scaled he)).mono ?_
    rw [Nat.cast_sub hm]
    exact le_of_eq (by ring)
  · exact Deg.zero

private lemma eval_cut (f d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) {z : σ → W p s (ZMod p)}
    (he : ∀ i, WLow (wt p) 1 (W.map (shift z) (e i)))
    {T : Type} [CommRing T] [Algebra (ZMod p) T] (x : σ → W p s T)
    (hx : ∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂)
    {a : T} (ha : waeval x d * a = 1) :
    waeval x (cut f d e b) =
      waeval x d ^ ⌊b⌋₊ *
        waeval (x + fun i => W.teich a * W.map (waeval x) (e i)) f := by
  rw [cut, map_sum, waeval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scale, ← algHom_waeval]
  split
  · rename_i hm
    have h : waeval x d ^ ⌊b⌋₊ * a ^ wtNat p m = waeval x d ^ (⌊b⌋₊ - wtNat p m) := by
      nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
    rw [map_mul, map_mul, map_pow, ← h]; ac_rfl
  · rename_i hm
    have hw : b < Finsupp.weight (wt p) m := by
      rw [← cast_wtNat]
      exact lt_of_not_ge fun h => hm (Nat.le_floor h)
    have hj : Jet z b (waeval e (monomial m (1 : (ZMod p)))) 0 := by
      rw [Jet, sub_zero, algHom_waeval]
      exact ((Low.monomial le_rfl).waeval_wt he).high hw
    rw [hx _ 0 hj, map_zero, mul_zero, mul_zero, mul_zero]

 

lemma zmap {T S F : Type} [CommRing T] [CommRing S] [FunLike F T S]
    [RingHomClass F T S] (φ : F) (x : σ → T) (g : MvPolynomial σ ℤ) :
    φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  refine (map_aeval x (φ : T →+* S) g).trans ?_
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ S)]
  rfl

private lemma expandZ (g : MvPolynomial σ ℤ) :
    expandW (map (algebraMap ℤ (W p s (ZMod p))) g) = aeval wx g := by
  rw [expandW, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ _)]

private lemma deg_expandZ {g : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C g) :
    WDeg (wt p) C (aeval wx g : W p s (WP σ s (ZMod p))) := by
  rw [← expandZ]
  exact (h.map _).expandW

private lemma low_expandZ {g : MvPolynomial σ ℤ} {z : σ → W p s (ZMod p)}
    (h : aeval z g = 0) :
    WLow (wt p) 1 (W.map (shift z) (aeval wx g : W p s (WP σ s (ZMod p)))) := by
  rw [← expandZ]
  exact WLow.expandW_shift ((eval_map ..).trans h)

variable [NeZero s]

variable (p s) in
 
def basePoly : MvPolynomial σ ℤ →ₐ[ℤ] (WP σ s (ZMod p)) :=
  aeval fun i => X (i, 0)

private lemma basePoly_def (g : MvPolynomial σ ℤ) :
    basePoly p s g = W.base (p := p) (aeval wx g) := by
  rw [zmap]; simp_rw [base_wx]; rfl

lemma waeval_basePoly {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (x : σ → W p s T) (g : MvPolynomial σ ℤ) :
    waeval x (basePoly p s g) = W.base (aeval x g) := by
  rw [basePoly_def, ← W.base_map, zmap]
  simp

lemma deg_basePoly {g : MvPolynomial σ ℤ} {C : ℝ}
    (h : Deg 1 C g) : Deg (wt p) C (basePoly p s g) := by
  rw [basePoly_def]
  exact (deg_expandZ h).slot_zero

 
private lemma exists_multiplier {Z : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C Z) :
    ∃ w : W p s (WP σ s (ZMod p)),
      WDeg (wt p) (((s : ℝ) - 1) * C) w ∧ aeval wx Z * w = W.teich (basePoly p s Z ^ s) := by
  let d : W p s (WP σ s (ZMod p)) := W.teich (basePoly p s Z)
  let r := d - aeval wx Z
  refine ⟨∑ i ∈ Finset.range s, d ^ i * r ^ (s - 1 - i), WDeg.sum ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hd : WDeg (wt p) C d := WDeg.teich (deg_basePoly h)
    refine ((hd.pow i).mul ((hd.sub (deg_expandZ h)).pow _)).mono ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact le_of_eq (by ring)
  · have hr : r ^ s = 0 := W.pow_s_eq_zero (by simp [r, d, basePoly_def])
    rw [show aeval wx Z = d - r from (sub_sub_cancel ..).symm, mul_comm,
      geom_sum₂_mul, hr, sub_zero, map_pow]

 






theorem retract {C : ℝ} {Z : MvPolynomial σ ℤ} {E : σ → MvPolynomial σ ℤ}
    (hZ : Deg 1 C Z) (hE : ∀ i, Deg 1 C (E i))
    {f Q G : (WP σ s (ZMod p))}
    (hfg : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : σ → W p s T),
      IsUnit (W.base (aeval x Z)) → (∀ i, aeval x Z * y i = aeval x (E i)) →
      waeval x Q * waeval (x + y) f = waeval x G)
    (b : ℝ) :
    ∃ R : (WP σ s (ZMod p)),
      (∀ v : σ → ℝ, 0 ≤ v → v ≤ 1 → ∀ B : ℝ, Deg (scaledWt p v) B f →
        Deg (scaledWt p v) (B + ⌊b⌋₊ * (s * C)) R) ∧
      ∀ z : σ → W p s (ZMod p), IsUnit (W.base (aeval z Z)) → (∀ i, aeval z (E i) = 0) →
        Jet z b (Q * R) (basePoly p s Z ^ (s * ⌊b⌋₊) * G) := by
  obtain ⟨w, hw, hzw⟩ := exists_multiplier (p := p) (s := s) hZ
  let d := basePoly p s Z ^ s
  let e := fun i => w * aeval wx (E i)
  refine ⟨cut f d e b, fun v v₀ v₁ B hf =>
    deg_cut v₀ v₁ b hf ((deg_basePoly hZ).pow s) (fun i =>
      (hw.mul (deg_expandZ (hE i))).mono (le_of_eq (by ring))), ?_⟩
  intro z hz hEz
  have he (i) : WLow (wt p) 1 (W.map (shift z) (e i)) := by
    dsimp only [e]
    rw [map_mul, ← zero_add (1 : ℝ)]
    exact (WLow.any (wt_nonneg p)).mul (low_expandZ (hEz i))
  apply jet_test
  intro T _ _ _ x hx
  rw [← waeval_basePoly] at hz
  have hu : IsUnit (waeval x (basePoly p s Z)) := by
    obtain ⟨g, -, hg⟩ := exists_jet_inverse hz b
    exact isUnit_iff_exists_inv.mpr ⟨waeval x g, by rw [← map_mul, hx _ _ hg, map_one]⟩
  have hud : IsUnit (waeval x d) := by unfold d; rw [map_pow]; exact hu.pow _
  rw [waeval_basePoly] at hu
  obtain ⟨a, ha⟩ := hud.exists_right_inv
  rw [map_mul, eval_cut f d e b he x hx ha, pow_mul, map_mul, map_pow _ d,
    mul_left_comm]
  rw [hfg T x _ hu]
  intro i
  have heq : aeval wx Z * e i = W.teich d * aeval wx (E i) := by
    unfold e; rw [← mul_assoc, hzw]
  apply_fun W.map (waeval x) at heq
  simp only [map_mul, zmap, map_waeval_wx, W.map_teich] at heq
  rw [mul_left_comm, heq, ← mul_assoc, ← map_mul, mul_comm a, ha, map_one, one_mul]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
