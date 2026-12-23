import B51FourAnchorSorted
import OMLMaskRUP
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
open OML.MaskRUP
inductive Src where
  | base (t : Tag)
  | order (r s x y : Nat)
deriving Inhabited

def proto (pool : List Nat) : Src→ Nat×Nat
  | .base t => encode pool t
  | .order r s x y => (0,mask pool [(r,x),(s,y)])

def checkSrc (canon pool : List Nat) (i : Nat) (pins : List Pick) : Src→ Bool
  | .base t => whereOK canon pool t && (match t with | .given p => pins.contains p | _ => true)
  | .order r s x y => decide (r<s ∧ x∈pool ∧ y∈pool ∧ x.testBit i=true ∧ y.testBit i=true ∧ y≤x)

structure Ctx (canon pool : List Nat) (i : Nat) (pins : List Pick) (rs : List (List Nat)) : Prop where
  spec : AnchorSpec canon rs
  complete : Covers pool rs
  plt : i<10
  outside : canon.countP (fun b=>b.testBit i)=0
  ordered : Sorted i rs
  units : ∀ u∈pins, chosen rs u

theorem source_ok {canon pool : List Nat} {i : Nat} {pins : List Pick} {rs : List (List Nat)}
    (h : Ctx canon pool i pins rs) {t : Src} (hs : checkSrc canon pool i pins t=true) :
    Sat (value pool rs) (proto pool t) := by
  cases t with
  | base t =>
    obtain ⟨hw,hc⟩ := Bool.and_eq_true_iff.mp hs
    apply sound h.spec h.complete hw
    cases t <;> try trivial
    rename_i u
    exact h.units u (List.contains_iff_mem.mp hc)
  | order r s x y =>
    obtain ⟨hrs,hx,hy,hbit,kbit,hxy⟩ := decide_eq_true_eq.mp hs
    exact sortedConflict h.spec h.complete h.plt h.outside h.ordered hrs hx hy hbit kbit hxy

def asClause (p : Nat×Nat) : Clause := ⟨p.1,p.2⟩
abbrev valOf (pool : List Nat) (rs : List (List Nat)) (j : Nat) := (value pool rs).testBit j=true

def sourceBatch (canon pool : List Nat) (pivot : Nat) (pins : List Pick) (db : Nat→Clause)
    (start : Nat) (tags : Array Src) : Bool :=
  (List.range tags.size).all (fun k=>let t := tags[k]?.getD default
    checkSrc canon pool pivot pins t && decide (asClause (proto pool t)=db (start+k)))

theorem sourceExtend {canon pool : List Nat} {i : Nat} {pins : List Pick} {rs : List (List Nat)}
    {db : Nat→Clause} {start : Nat} {tags : Array Src} (h : Ctx canon pool i pins rs)
    (old : Prefix (valOf pool rs) db start) (hk : sourceBatch canon pool i pins db start tags=true) :
    Prefix (valOf pool rs) db (start+tags.size) := by
  intro j hj
  by_cases lt : j<start
  · exact old j lt
  · let k := j-start
    have hk' : k<tags.size := by dsimp [k]; omega
    have he : start+k=j := by dsimp [k]; omega
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hk k (List.mem_range.mpr hk'))
    have H := source_ok h hw
    have eq := decide_eq_true_eq.mp hs
    rw [←he,←eq]
    exact OML.MaskRUP.ofMaskSat H

#print axioms sourceExtend
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
