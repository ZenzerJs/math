import Tree13InfiniteWitness
import GeneralConventionalTree
open Tree13.Infinite
namespace PencilUpper
abbrev Mode := Fin 3

def bonus (m : Mode) : Nat := ([0,5,9] : List Nat).get m
def cap (m : Mode) : Nat := ([0,2,3] : List Nat).get m

def seeds (m : Mode) : List (Fin 13) :=
  if m=0 then List.finRange 13
  else if m=1 then ((List.finRange 13).filter (fun l=>l≠4))++[1,6,10,0,5,9]
  else (List.finRange 13)++[1,6,10,0,5,9,3,8,12]

def kindSig (l : Fin 13) : List (Fin 13 × Unit) :=
  ((List.finRange 13).filter (fun c=>main c (.inl l))).map (fun c=>(c,()))

theorem kind_mem (l c : Fin 13) :
    (c,())∈kindSig l ↔ main c (.inl l)=true := by
  simp [kindSig,List.mem_map,List.mem_filter]

theorem kind_intersect (l j : Fin 13) :
    SunflowerReplacement.intersection (kindSig l) (kindSig j) := by
  obtain ⟨c,hc⟩ := signatures_meet.1 l j
  have hm : main c (.inl l)=true ∧ main c (.inl j)=true := by
    simpa [shared,extra] using hc
  exact ⟨(c,()),(kind_mem l c).mpr hm.1,(kind_mem j c).mpr hm.2⟩

theorem seed_length : ∀ m : Mode, (seeds m).length=13+bonus m := by decide
theorem seed_load : ∀ m : Mode, ∀ c : Fin 13,
    SunflowerReplacement.incidence (c,()) ((seeds m).map kindSig)≤4+cap m := by decide
theorem base_load : ∀ c : Fin 13,
    SunflowerReplacement.incidence (c,()) ((List.finRange 13).map kindSig)=4 := by decide

def uniform : Nat → List (Fin 13)
  | 0 => []
  | h+1 => List.finRange 13 ++ uniform h

theorem uniform_length (h : Nat) : (uniform h).length=13*h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [uniform,ih,Nat.mul_add,Nat.add_comm]

def kinds (h : Nat) (m : Mode) := uniform (h-1)++seeds m

theorem kinds_length (h : Nat) (hh : 1≤h) (m : Mode) :
    (kinds h m).length=13*h+bonus m := by
  simp [kinds,uniform_length,seed_length]
  omega

private theorem incidence_append {A : Type} [DecidableEq A] (a : A) (S T : List (List A)) :
    SunflowerReplacement.incidence a (S++T)=SunflowerReplacement.incidence a S+SunflowerReplacement.incidence a T := by
  induction S with
  | nil => simp [SunflowerReplacement.incidence]
  | cons s S ih => simp [SunflowerReplacement.incidence,ih,Nat.add_assoc]

theorem uniform_load (h : Nat) (c : Fin 13) :
    SunflowerReplacement.incidence (c,()) ((uniform h).map kindSig)=4*h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [uniform,List.map_append,incidence_append,base_load,ih]
    omega

theorem kinds_load (h : Nat) (hh : 1≤h) (m : Mode) (c : Fin 13) :
    SunflowerReplacement.incidence (c,()) ((kinds h m).map kindSig)≤4*h+cap m := by
  rw [kinds,List.map_append,incidence_append,uniform_load]
  have h1 := seed_load m c
  omega

private theorem get_map {A : Type} (xs : List A) :
    ((List.finRange xs.length).map xs.get)=xs := by
  apply List.ext_get
  · simp
  · intro n h1 h2
    simp [List.get_eq_getElem,List.getElem_finRange]

def sig (h : Nat) (m : Mode) (v : Fin ((kinds h m).length)) : List (Fin 13 × Unit) :=
    kindSig ((kinds h m).get v)

theorem sigs_eq (h : Nat) (m : Mode) :
    ((GraphSignature.vertexList ((kinds h m).length)).map (sig h m))=(kinds h m).map kindSig := by
  change ((List.finRange (kinds h m).length).map (kindSig ∘ (kinds h m).get))=_
  rw [← List.map_map,get_map]

theorem sym_upper (h : Nat) (hh : 1≤h) (m : Mode) :
    ∃ colour : Fin ((kinds h m).length)→Fin ((kinds h m).length)→Fin 13,
      (∀ v w,colour v w=colour w v) ∧
      ∀ (c : Fin 13) (R : Fin ((kinds h m).length)→Fin ((kinds h m).length)→Prop),
        GeneralForest.Tree.GraphTree R → GeneralForest.Tree.graphColourEdges colour c R≤4*h+cap m-1 := by
  have hpos : 0<(kinds h m).length := by rw [kinds_length h hh]; omega
  letI : NeZero ((kinds h m).length) := ⟨by omega⟩
  have hone : ∀ v,GraphSignature.onePerColour (sig h m v) := by intro v c a b ha hb; exact Subsingleton.elim _ _
  have hpair : ∀ v w,SunflowerReplacement.intersection (sig h m v) (sig h m w) := fun v w=>kind_intersect _ _
  let colour := GraphSignature.symColour (sig h m) hpair
  have hs : ∀ v w,colour v w=colour w v := GraphSignature.symColour_symmetric _ _
  refine ⟨colour,hs,?_⟩
  intro c R hR
  have htree := (GeneralForest.Tree.monochromatic_tree_exact_conventional colour hs c).1 R hR
  have hrank := GraphSignature.reverse_numeric_rank_bound (sig h m) hone hpair c [()] (by simp) (by intro v l hm; cases l; simp)
  have hload := kinds_load h hh m c
  change _≤SunflowerReplacement.rankSum [(c,())] ((GraphSignature.vertexList ((kinds h m).length)).map (sig h m)) at hrank
  rw [sigs_eq] at hrank
  simp only [SunflowerReplacement.rankSum,Nat.add_zero] at hrank
  exact Nat.le_trans htree (Nat.le_trans hrank (by omega))

theorem conventional_upper (h : Nat) (hh : 1≤h) (m : Mode) :
    ∃ colour : Fin (13*h+bonus m)→Fin (13*h+bonus m)→Fin 13,
      (∀ v w,colour v w=colour w v) ∧
      ∀ (c : Fin 13) (R : Fin (13*h+bonus m)→Fin (13*h+bonus m)→Prop),
        GeneralForest.Tree.GraphTree R → GeneralForest.Tree.graphColourEdges colour c R≤4*h+cap m-1 := by
  have hu := sym_upper h hh m
  rwa [kinds_length h hh m] at hu
#print axioms seed_load
#print axioms conventional_upper
end PencilUpper
