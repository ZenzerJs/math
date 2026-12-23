import B51FourAnchorSorted
import OMLMaskRUP
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
open OML.MaskRUP

def canon : List Nat := [7, 25, 42, 52]
def pool : List Nat := [7, 12, 18, 25, 33, 42, 52, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384, 513, 514, 516, 520, 528, 544, 576, 640, 768]
theorem poolProof : poolOK canon pool = true := by decide +kernel

abbrev Tags := List Tag
def pinOK (pins : List Pick) (t : Tag) : Bool :=
  match t with
  | .given p => decide (p ∈ pins)
  | _ => true
theorem pin_sound {pins : List Pick} {rs : List (List Nat)} (h : ∀ p∈pins,chosen rs p)
    {t : Tag} (ht : pinOK pins t = true) : conditional rs t := by
  cases t with
  | given p => exact h p (decide_eq_true_eq.mp ht)
  | _ => trivial

def checkTag (db : Nat → Clause) (pins : List Pick) (k : Nat) (t : Tag) : Bool :=
  whereOK canon pool t && pinOK pins t &&
    ((db k).pos == (encode pool t).1) && ((db k).neg == (encode pool t).2)
def chunk (db : Nat → Clause) (pins : List Pick) (lo : Nat) (ts : Array Tag) : Bool :=
  (List.range ts.size).all (fun j => (ts[j]?).any (fun t => checkTag db pins (lo+j) t))
def actual (rs : List (List Nat)) : Nat → Prop := fun j => (value pool rs).testBit j = true

theorem checkSource {db : Nat → Clause} {pins : List Pick} {rs : List (List Nat)}
    (h : AnchorSpec canon rs) (hs : ∀ p∈pins,chosen rs p) {k : Nat} {t : Tag}
    (good : checkTag db pins k t = true) : Holds (actual rs) (db k) := by
  simp only [checkTag,Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨⟨⟨ha,hp⟩,he⟩,hn⟩ := good
  rcases hc : db k with ⟨p,n⟩
  have hh := MaskClause.sound h (covers_of_poolOK h poolProof) ha (pin_sound hs hp)
  have eqp : p = (encode pool t).1 := by simpa [hc] using he
  have eqn : n = (encode pool t).2 := by simpa [hc] using hn
  change value pool rs &&& (encode pool t).1 ≠ 0 ∨
    value pool rs &&& (encode pool t).2 ≠ (encode pool t).2 at hh
  rw [← eqp,←eqn] at hh
  exact ofMaskSat hh

theorem appendChunk {db : Nat → Clause} {pins : List Pick} {rs : List (List Nat)}
    (h : AnchorSpec canon rs) (hs : ∀ p∈pins,chosen rs p) {lo : Nat} {ts : Array Tag}
    (prev : Prefix (actual rs) db lo) (good : chunk db pins lo ts = true) :
    Prefix (actual rs) db (lo+ts.size) := by
  intro k hk
  by_cases h0 : k < lo
  · exact prev k h0
  · let j := k-lo
    have hj : j < ts.size := by omega
    have eq : lo+j=k := by omega
    have hh := List.all_eq_true.mp good j (List.mem_range.mpr hj)
    change ts[j]?.any (fun t => checkTag db pins (lo+j) t) = true at hh
    rw [eq,Array.getElem?_eq_getElem hj] at hh
    exact checkSource h hs hh

#print axioms appendChunk
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
