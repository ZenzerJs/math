import Fano12Recovered
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def AU : List (List Mask) := [[9, 10, 12, 17, 18, 20, 33, 34, 36, 65], [9, 10, 12, 17, 18, 20, 33, 65, 66, 68], [9, 10, 12, 17, 18, 20, 33, 66, 72, 80], [9, 10, 12, 17, 18, 20, 65, 66, 72, 96], [9, 10, 12, 17, 18, 33, 36, 65, 66, 72], [9, 10, 12, 17, 18, 33, 36, 66, 68, 80], [9, 10, 12, 17, 18, 33, 65, 66, 68, 72], [9, 10, 12, 17, 18, 65, 66, 68, 72, 80], [9, 10, 12, 17, 65, 66, 68, 72, 80, 96], [9, 10, 17, 18, 36, 65, 66, 68, 72, 96], [9, 10, 17, 20, 34, 65, 66, 68, 72, 96]]
abbrev Record := List Mask × List Mask × Nat × List Mask

def okA (x : Record) : Bool :=
  let (A,C,p,R) := x
  C.all A.contains && AM.toList.contains p && AU.contains R && (C.map (ren p)).isPerm R

def raw (x : Record) : List Mask := x.1

theorem joinRaw {t u : List Record} {P L : List Mask} {x : Mask} {k : Nat}
    (left : t.map raw = (choose k L).map (fun r=> (P++[x])++r))
    (right : u.map raw = (choose (k+1) L).map (P++·)) :
    (t++u).map raw = (choose (k+1) (x::L)).map (P++·) := by
  simp only [List.map_append,choose,List.map_map,Function.comp_def,List.append_assoc,List.singleton_append] at *
  rw [left,right]

theorem joinOK {t u : List Record} (l : t.all okA=true) (r : u.all okA=true) :
    (t++u).all okA=true := by
  simp only [List.all_append,l,r,Bool.and_self]

theorem maps_valid (p : Nat) (hp : AM.toList.contains p = true) :
    moveOK p=true ∧ fixOK fAxes p=true := by
  have mem : p∈AM.toList := by
    exact List.contains_iff_mem.mp hp
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp Amoves p mem)

theorem transfer_table {T : List Record}
    (src : T.map raw = choose 11 aAxes) (ok : T.all okA=true)
    {A : List Mask} (h : A∈choose 11 aAxes) :
    ∃ C : List Mask, C⊆A ∧ ∃ p R, R∈AU ∧ moveOK p=true ∧
      fixOK fAxes p=true ∧ (C.map (ren p)).Perm R := by
  rw [← src] at h
  obtain ⟨⟨a,c,p,r⟩,ht,rfl⟩ := List.mem_map.mp h
  have hv := List.all_eq_true.mp ok _ ht
  change ((c.all a.contains && AM.toList.contains p && AU.contains r) &&
    (c.map (ren p)).isPerm r)=true at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨m1,m2⟩ := maps_valid _ hv.1.1.2
  exact ⟨c,(fun w hw=>List.contains_iff_mem.mp (List.all_eq_true.mp hv.1.1.1 _ hw)),p,r,
    List.contains_iff_mem.mp hv.1.2,m1,m2,List.isPerm_iff.mp hv.2⟩

end ShanDenseSearch.Fano2427Design
