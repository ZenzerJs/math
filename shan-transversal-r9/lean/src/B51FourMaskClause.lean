import B51Four456ActualAnchor
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix
namespace MaskClause
open B50Common RainbowB49
abbrev Pick := Nat × Nat
def row (rs : List (List Nat)) (c : Nat) := rs[c]?.getD []
def slot (pool : List Nat) (p : Pick) := p.1*pool.length+pool.idxOf p.2
def mask (pool : List Nat) (ps : List Pick) := linkBits (ps.map (slot pool))
def value (pool : List Nat) (rs : List (List Nat)) :=
  linkBits ((List.range rs.length).flatMap (fun c=>(row rs c).map (fun b=>slot pool (c,b))))
def Sat (x : Nat) (cl : Nat × Nat) : Prop := x &&& cl.1 ≠ 0 ∨ x &&& cl.2 ≠ cl.2

def Covers (pool : List Nat) (rs : List (List Nat)) : Prop := ∀ r∈rs, r⊆pool
theorem row_eq {rs : List (List Nat)} {c : Nat} (hc : c<rs.length) : row rs c=rs[c] := by
  simp [row,List.getElem?_eq_getElem hc]
theorem row_mem {rs : List (List Nat)} {c : Nat} (hc : c<rs.length) : row rs c∈rs :=
  row_eq hc ▸ List.getElem_mem hc
theorem row_inj {rs : List (List Nat)} (hn : rs.Nodup) {c d : Nat} (hc : c<rs.length) (hd : d<rs.length)
    (h : row rs c=row rs d) : c=d := by
  rw [row_eq hc,row_eq hd] at h
  have hh := (List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hn))
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
  · exact hh _ _ hc hd hlt h
  · exact hh _ _ hd hc hlt h.symm

theorem pick_eq {pool : List Nat} {a b : Pick} (ha : a.2∈pool) (hb : b.2∈pool)
    (h : slot pool a=slot pool b) : a=b := by
  obtain ⟨r,x⟩ := a
  obtain ⟨s,y⟩ := b
  change r*pool.length+pool.idxOf x=s*pool.length+pool.idxOf y at h
  change x∈pool at ha
  change y∈pool at hb
  have hx := List.idxOf_lt_length_iff.mpr ha
  have hy := List.idxOf_lt_length_iff.mpr hb
  have hL : 0<pool.length := by omega
  have rr : r=s := by
    have hh := congrArg (fun t=>t / pool.length) h
    simpa [Nat.mul_comm _ pool.length,Nat.mul_add_div hL, Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy] using hh
  subst s
  have hi : pool.idxOf x=pool.idxOf y := Nat.add_left_cancel h
  have hxm := List.getElem_idxOf hx
  have hym := List.getElem_idxOf hy
  rw [←hxm,←hym]
  congr 2

def chosen (rs : List (List Nat)) (p : Pick) : Prop := p.1<rs.length ∧ p.2∈row rs p.1

theorem val_bit {pool : List Nat} {rs : List (List Nat)} (hp : Covers pool rs)
    {p : Pick} (hb : p.2∈pool) : (value pool rs).testBit (slot pool p)=true ↔ chosen rs p := by
  rw [value,linkBits_mem]
  constructor
  · intro h
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hbIn,he⟩ := List.mem_map.mp hm
    have hc' := List.mem_range.mp hc
    have heq : (c,b)=p := pick_eq (hp _ (row_mem hc') hbIn) hb he
    subst p
    exact ⟨hc',hbIn⟩
  · rintro ⟨hc,hm⟩
    exact List.mem_flatMap.mpr ⟨p.1,List.mem_range.mpr hc,List.mem_map.mpr ⟨p.2,hm,rfl⟩⟩

theorem pos {pool : List Nat} {rs : List (List Nat)} (hc : Covers pool rs) {xs : List Pick}
    {p : Pick} (h : p∈xs) (hh : chosen rs p) : Sat (value pool rs) (mask pool xs,0) := by
  left
  intro he
  have hb := (val_bit hc (hc _ (row_mem hh.1) hh.2)).mpr hh
  have hm : (mask pool xs).testBit (slot pool p)=true :=
    (linkBits_mem _ _).mpr (List.mem_map.mpr ⟨p,h,rfl⟩)
  have hf := congrArg (fun n=>Nat.testBit n (slot pool p)) he
  change ((value pool rs) &&& mask pool xs).testBit (slot pool p)=(0:Nat).testBit (slot pool p) at hf
  simp [hb,hm] at hf

theorem neg {pool : List Nat} {rs : List (List Nat)} (hc : Covers pool rs) {xs : List Pick}
    (hb : ∀ p∈xs, p.2∈pool) (h : (∀ p∈xs,chosen rs p) → False) :
    Sat (value pool rs) (0,mask pool xs) := by
  right
  intro he
  apply h
  intro p hp
  apply (val_bit hc (hb p hp)).mp
  have hm : (mask pool xs).testBit (slot pool p)=true :=
    (linkBits_mem _ _).mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hh := congrArg (fun n=>Nat.testBit n (slot pool p)) he
  change ((value pool rs) &&& mask pool xs).testBit (slot pool p)=(mask pool xs).testBit (slot pool p) at hh
  simpa [hm] using hh
end MaskClause
end ShanRankNineArithmetic.B51Geometry.FourSix
