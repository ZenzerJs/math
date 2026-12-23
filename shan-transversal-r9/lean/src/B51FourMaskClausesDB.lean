import B51FourMaskClauses
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
open B50Common RainbowB49
inductive Tag where
  | covering (i : Nat) (cs : List Nat)
  | sameRow (r x y : Nat)
  | sameBlock (r s x : Nat)
  | twoTriples (r s x y : Nat)
  | forbidden (ps : List Pick)
  | given (p : Pick)

def whereOK (canon pool : List Nat) (t : Tag) : Bool :=
  match t with
  | .covering i cs => decide (i<10) && decide cs.Nodup && cs.all (fun c=>decide (c<4)) &&
      decide (canon.countP (fun b=>b.testBit i)<cs.length)
  | .sameRow _ x y => decide (x∈pool ∧ y∈pool ∧ x≠y ∧ overlap 10 x y≠0)
  | .sameBlock r s x => decide (x∈pool ∧ r≠s)
  | .twoTriples r s x y => decide (x∈pool ∧ y∈pool ∧ r≠s ∧ overlap 10 x x=3 ∧ overlap 10 y y=3)
  | .forbidden ps => ps.all (fun p=>decide (p.2∈pool)) && decide ((ps.map Prod.fst).Nodup) &&
      decide (ps.length=3 ∨ ps.length=4) && bad canon ps
  | .given _ => true

def encode (pool : List Nat) (t : Tag) : Nat×Nat :=
  match t with
  | .covering i cs => (mask pool (coverage pool i cs),0)
  | .sameRow r x y => (0,mask pool [(r,x),(r,y)])
  | .sameBlock r s x => (0,mask pool [(r,x),(s,x)])
  | .twoTriples r s x y => (0,mask pool [(r,x),(s,y)])
  | .forbidden ps => (0,mask pool ps)
  | .given p => (mask pool [p],0)

def conditional (rs : List (List Nat)) (t : Tag) : Prop :=
  match t with | .given p => chosen rs p | _ => True

theorem sound {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : Covers pool rs) {t : Tag} (hs : whereOK canon pool t=true) (hg : conditional rs t) :
    Sat (value pool rs) (encode pool t) := by
  cases t with
  | covering i cs =>
    simp only [whereOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    exact cover h hc hs.1.1.1 hs.1.1.2 hs.1.2 hs.2
  | sameRow r x y =>
    obtain ⟨hb,hf,hn,ho⟩ := decide_eq_true_eq.mp hs
    exact same h hc hb hf hn ho
  | sameBlock r s x =>
    obtain ⟨hb,hn⟩ := decide_eq_true_eq.mp hs
    exact shared h hc hb hn
  | twoTriples r s x y =>
    obtain ⟨hb,hf,hn,hb3,hf3⟩ := decide_eq_true_eq.mp hs
    exact lifts h hc hb hf hn hb3 hf3
  | forbidden ps =>
    simp only [whereOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    exact rainbow h hc hs.1.1.1 hs.1.1.2 hs.1.2 hs.2
  | given p => exact pos hc (by simp) hg

def allow (canon : List Nat) (b : Nat) : Bool :=
  (decide (overlap 10 b b=2) && canon.all (fun v=>decide (overlap 10 b v≤1))) ||
  (canon.contains b && decide (overlap 10 b b=3))
def poolOK (canon pool : List Nat) : Bool :=
  (List.range 1024).all (fun b=> !(allow canon b) || pool.contains b)

theorem covers_of_poolOK {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : poolOK canon pool=true) : Covers pool rs := by
  intro r hr b hb
  obtain ⟨hlt,hv⟩ := h.admissible r hr b hb
  have ok : allow canon b=true := by
    simpa [allow,List.all_eq_true,List.contains_iff_mem] using hv
  have hh := List.all_eq_true.mp hc b (List.mem_range.mpr hlt)
  simpa [ok,List.contains_iff_mem] using hh
#print axioms sound
#print axioms covers_of_poolOK
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
