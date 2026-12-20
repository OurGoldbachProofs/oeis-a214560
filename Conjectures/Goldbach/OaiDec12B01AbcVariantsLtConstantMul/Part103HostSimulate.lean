import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part103HostSimulateBase2

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
section

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable {s : Scale}

/-- The soup satisfies the simulation budgets. -/
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))) c)

theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩)

theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)

theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (((10^200)^3*10^10))) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        exact (Nat.le_trans (BoundCore.R_add s true (S.data.coord.len * arity s) (arity s) ⟨0,(2*((10^200)^3)),0,1⟩
            1 1 (by
              exact BoundCore.R_mul s true S.data.coord.len (arity s) ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(((10^200)^3)),0,1⟩
                (BoundCore.R_trans true S.data.coord.len (arity s) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
                S.data.coord_fast.len_le (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
                (BoundCore.v_B s (((10^200)^3))))) (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v
                s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3))))) (BoundCore.R_trans true (arity
            s) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^3)),0,1⟩) (BoundCore.R_of_eq
            true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3))))
            (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(2*((10^200)^3)),0,1⟩ (by decide +kernel)))))
            (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(2*((10^200)^3)),0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩
            (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10))) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^10)))))))
    · exact ((r.dst_easy j).patch _).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10)))))))
  · exact (r.amount_easy j).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
      ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
      (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10)))))))

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

/-! ## Legal payloads -/

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
      ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
      (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩

def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def base (s : Scale) : s.pid := fun _ => false

def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by exact (Nat.le_trans (by
        exact BoundCore.L_mul s true s.N (s.B (peak - gap / 10)) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq
          true s.N (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_trans true
          (s.B (peak - gap / 10)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩))
          (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.R_of_eq true (s.B (peak - gap / 10))
          (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩)) (BoundCore.L_B s ((10^101
          - 1)*((10^200)^4*10^99)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,((10^101
          - 1)*((10^200)^4*10^99))⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt
      (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))
      (by
        exact BoundCore.L_pow s false 2 (span s) ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (BoundCore.L_lit_lo
          s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10))) (BoundCore.v
          s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩

def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by exact (Nat.le_trans (BoundCore.R_trans true (s.D + 1) (Nat.pow 2 ((BoundCore.v s ⟨0,1000000,0,2⟩).add
      1)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,3⟩)) (BoundCore.L_add s.D 1 (BoundCore.v s ⟨0,1000000,0,2⟩)
      (by
        exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
          2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
          s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,0⟩))
      (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,2⟩)) (BoundCore.L_lit_hi s 1 0 (by decide +kernel)) (Nat.le_of_lt
      (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,0⟩ ⟨0,1000000,0,2⟩ (by decide +kernel)))))) (BoundCore.R_two
      true ((BoundCore.v s ⟨0,1000000,0,2⟩).add 1) (BoundCore.v s ⟨0,1000000,0,3⟩) (BoundCore.R_add s
      true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
      s ⟨0,1000000,0,3⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (span s) ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (BoundCore.L_lit_lo
          s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10))) (BoundCore.v
          s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (((10^200)^3*10^20))) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
      ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^20)))
      (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20))))))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (span s + 2) (arity s + 3) ⟨0,(((10^200)^3*10^10)),0,2⟩ ⟨0,(((10^200)^3)),0,2⟩
          (BoundCore.R_add s true (span s) 2 ⟨0,(((10^200)^3*10^10)),0,1⟩ 1 1 (BoundCore.R_of_eq true
          (s.B (((10^200)^3*10^10))) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))
          (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
          (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (arity
          s) 3 ⟨0,(((10^200)^3)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s
          ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))) (BoundCore.R_trans true 3 (BoundCore.v
          s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s
          ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(((10^200)^3)),0,1⟩
          (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)
      + ((10^200)^3)),0,4⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false
      (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20))))))))

theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (((10^200)^3*10^20))) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^20)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10))) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3*10^10)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)),0,1⟩
        ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^20)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))))⟩

theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (((10^200)^3*10^30))) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      exact (Nat.le_trans (BoundCore.R_add s true (s.pidCodec.len * (0 + 2) + s.B (((10^200)^3*10^20)) + 0)
          1 ⟨0,(((10^200)^3*10^20)),0,2⟩ 2 1 (BoundCore.R_add s true (s.pidCodec.len * (0 + 2) + s.B (((10^200)^3*10^20)))
          0 ⟨0,(((10^200)^3*10^20)),0,2⟩ 2 0 (BoundCore.R_add s true (s.pidCodec.len * (0 + 2)) (s.B (((10^200)^3*10^20)))
          ⟨0,(((10^200)^3*10^20)),0,1⟩ 1 1 (BoundCore.R_trans true (s.pidCodec.len * (0 + 2)) (BoundCore.v
          s ⟨0,1000000,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (by
            exact BoundCore.R_mul s true s.pidCodec.len (0 + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_trans
              true s.pidCodec.len s.L (BoundCore.v s ⟨0,1000000,0,1⟩) (Eq.le (Scale.pid_len s)) (BoundCore.R_of_eq
              true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))) (BoundCore.R_add
              s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
              s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
          true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B
          s (((10^200)^3*10^20))))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s
          ⟨0,(((10^200)^3*10^20)),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
          s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^20)),0,0⟩))) (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,(((10^200)^3*10^20)),0,3⟩ ⟨0,(((10^200)^3*10^30)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
          false (s.B (((10^200)^3*10^30))) (BoundCore.v s ⟨0,(((10^200)^3*10^30)),0,1⟩) (BoundCore.v_B
          s (((10^200)^3*10^30)))))))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true 0 (s.B (((10^200)^3*10^10))) ⟨0,(((10^200)^3*10^10)),0,0⟩
          0 1 (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,0⟩)
          (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros
          s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^10)),0,0⟩)) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))) (Nat.le_trans
          (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)),0,1⟩ ⟨0,(((10^200)^3*10^30)),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^30))) (BoundCore.v s ⟨0,(((10^200)^3*10^30)),0,1⟩)
          (BoundCore.v_B s (((10^200)^3*10^30)))))))

theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    exact (Nat.le_trans (BoundCore.R_add s true ((dataCodec s).len * (0 + 2) + (0 + (arity s + (dataCodec
        s).len * (s.B (((10^200)^3*10^20)) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30))
        + 2) + 2)) + 1)) 1 ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,7⟩ 7 1 (BoundCore.R_add s true
        ((dataCodec s).len * (0 + 2)) (0 + (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) +
        2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) + 2)) + 1) ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,1⟩ 1 6 (BoundCore.R_trans true ((dataCodec s).len * (0 + 2)) (BoundCore.v
        s ⟨0,(((10^200)^3*10^20)),0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (by
          exact BoundCore.R_mul s true (dataCodec s).len (0 + 2) ⟨0,(((10^200)^3*10^20)),0,1⟩ ⟨0,0,0,2⟩
            (BoundCore.R_trans true (dataCodec s).len (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩)
            (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^20))))) (BoundCore.R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq
            true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^20)),0,2⟩
        ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true
        (0 + (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2) + 2) + (0 + (s.B (10 ^ 9) +
        (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) + 2))) 1 ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,5⟩
        5 1 (BoundCore.R_add s true (0 + (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2)
        + 2)) (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) + 2)) ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,1⟩ 1 4 (BoundCore.R_trans true (0 + (arity s + (dataCodec s).len * (s.B
        (((10^200)^3*10^20)) + 2) + 2)) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,4⟩) (BoundCore.v s
        ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_add s true 0 (arity s + (dataCodec
        s).len * (s.B (((10^200)^3*10^20)) + 2) + 2) ⟨0,(2*((10^200)^3*10^20)),0,0⟩ 0 4 (BoundCore.R_trans
        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,0⟩) (BoundCore.R_of_eq
        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(2*((10^200)^3*10^20)),0,0⟩))
        (BoundCore.R_add s true (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2)) 2 ⟨0,(2*((10^200)^3*10^20)),0,3⟩
        3 1 (BoundCore.R_add s true (arity s) ((dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2)) ⟨0,(2*((10^200)^3*10^20)),0,1⟩
        1 2 (BoundCore.R_trans true (arity s) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B
        s (((10^200)^3)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(2*((10^200)^3*10^20)),0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (dataCodec s).len (s.B (((10^200)^3*10^20)) + 2) ⟨0,(((10^200)^3*10^20)),0,1⟩
            ⟨0,(((10^200)^3*10^20)),0,2⟩ (BoundCore.R_trans true (dataCodec s).len (s.B (((10^200)^3*10^20)))
            (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (fast_data s 0).len_le (BoundCore.R_of_eq true
            (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))
            (BoundCore.R_add s true (s.B (((10^200)^3*10^20))) 2 ⟨0,(((10^200)^3*10^20)),0,1⟩ 1 1 (BoundCore.R_of_eq
            true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B
            s (((10^200)^3*10^20)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
            s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
            s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,2⟩ ⟨0,(2*((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(2*((10^200)^3*10^20)),0,4⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))
        (BoundCore.R_add s true 0 (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) +
        2) ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,0⟩ 0 4 (BoundCore.R_trans true 0 (BoundCore.v
        s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,0⟩) (BoundCore.R_of_eq
        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,0⟩)) (BoundCore.R_add s true (s.B (10 ^ 9) + (dataCodec s).len * (s.B
        (((10^200)^3*10^30)) + 2)) 2 ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,3⟩ 3 1 (BoundCore.R_add
        s true (s.B (10 ^ 9)) ((dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2)) ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,1⟩ 1 2 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
        (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq true (s.B
        (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(10^9),0,1⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (dataCodec s).len (s.B (((10^200)^3*10^30)) + 2) ⟨0,(((10^200)^3*10^20)),0,1⟩
            ⟨0,(((10^200)^3*10^30)),0,2⟩ (BoundCore.R_trans true (dataCodec s).len (s.B (((10^200)^3*10^20)))
            (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (fast_data s 0).len_le (BoundCore.R_of_eq true
            (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))
            (BoundCore.R_add s true (s.B (((10^200)^3*10^30))) 2 ⟨0,(((10^200)^3*10^30)),0,1⟩ 1 1 (BoundCore.R_of_eq
            true (s.B (((10^200)^3*10^30))) (BoundCore.v s ⟨0,(((10^200)^3*10^30)),0,1⟩) (BoundCore.v_B
            s (((10^200)^3*10^30)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
            s ⟨0,(((10^200)^3*10^30)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
            s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^30)),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))) (Nat.le_trans
        (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,8⟩ ⟨0,(((10^200)^3*10^100)),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^100))) (BoundCore.v s ⟨0,(((10^200)^3*10^100)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3*10^100)))))))

/-! ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by exact (Nat.le_trans (BoundCore.R_of_eq true 4 (BoundCore.v s ⟨0,0,0,4⟩) (BoundCore.v_lit s 4)) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,4⟩ ⟨0,30000,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.v_B s 30000))))
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

/-! ## Checking the count -/

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

set_option maxRecDepth 5000 in
theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

set_option maxRecDepth 5000 in
theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

set_option maxRecDepth 5000 in
theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

/-! ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

set_option maxRecDepth 5000 in
theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]

end Session
end Sim

set_option maxRecDepth 5000 in
theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end
end
