import FanoU2TwoSided
import Fano235Orbit
namespace ShanDenseSearch.FanoOneMissing
open ShanDenseSemantics
open Fano235 (combinations)
abbrev axes := Fano235.axes
abbrev fOpts := Fano235.options
abbrev aPairs := FanoMRV.aPairs
def aOpts (p : Mask) := FLabels.map (fun v => p ||| (1 <<< v))
abbrev Hit (opts H : List Mask) := ∃ t ∈ opts, t ∈ H
def mk (b : Bool) (f : Mask → List Mask) (p : Mask) : Slot := (b, f p)

private theorem tailFalse (L : List Mask) (a : Mask → List Mask) (k : Nat) :
    splitF (L.map (mk false a)) k = if k=0 then [L.map (mk false a)] else [] := by
  induction L with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    change (splitF (xs.map (mk false a)) k).map ((false,a x)::·) = _
    rw [ih]
    split <;> rfl

private theorem pickFirst {L T : List Mask} {k : Nat} {f a : Mask → List Mask} {P}
    (h : P ∈ splitF (L.map (mk true f) ++ T.map (mk false a)) k) :
    ∃ B ∈ combinations k L, P = B.map (mk true f) ++ T.map (mk false a) := by
  induction L generalizing P k with
  | nil =>
    simp only [List.map_nil,List.nil_append] at h
    rw [tailFalse] at h
    cases k with
    | zero =>
      have e : P = T.map (mk false a) := by simpa using h
      exact ⟨[],by simp [combinations],e⟩
    | succ k => simp at h
  | cons x xs ih =>
    cases k with
    | zero =>
      obtain ⟨B,hb,e⟩ := ih (k:=0) h
      have eb : B = [] := by simpa [combinations] using hb
      exact ⟨B,by simpa [combinations] using eb,e⟩
    | succ k =>
      change P ∈ (splitF (xs.map (mk true f) ++ T.map (mk false a)) k).map
        ((true,f x)::·) ++ splitF _ (k+1) at h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp h
        obtain ⟨B,hb,rfl⟩ := ih hq
        exact ⟨x::B, List.mem_append_left _ (List.mem_map.mpr ⟨B,hb,rfl⟩),rfl⟩
      · obtain ⟨B,hb,rfl⟩ := ih h
        exact ⟨B,List.mem_append_right _ hb,rfl⟩

private theorem fixedFront {L T : List Mask} {k : Nat} {f a : Mask → List Mask} {P}
    (h : P ∈ splitF (L.map (mk false f) ++ T.map (mk true a)) k) :
    ∃ C ∈ combinations k T, P = L.map (mk false f) ++ C.map (mk true a) := by
  induction L generalizing P with
  | nil =>
    obtain ⟨C,hC,eq⟩ := pickFirst (L:=T) (T:=[]) (f:=a) (a:=f) (P:=P)
      (by simpa using h : P ∈ splitF (T.map (mk true a) ++ [].map (mk false f)) k)
    exact ⟨C,hC,by simpa using eq⟩
  | cons x xs ih =>
    change P ∈ (splitF _ k).map ((false,f x)::·) at h
    obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨C,hC,rfl⟩ := ih hq
    exact ⟨C,hC,rfl⟩

theorem part_pairs {m w : Nat} {P : List Slot} (h : P ∈ FanoU2TwoSided.allParts m w) :
   ∃ B ∈ combinations w axes, ∃ C ∈ combinations (m-4-2-w) aPairs,
     P = B.map (mk true fOpts) ++ C.map (mk false aOpts) := by
  obtain ⟨Q,hq,hP⟩ := List.mem_flatMap.mp h
  have hs : FanoU2TwoSided.slots = axes.map (mk true fOpts) ++ aPairs.map (mk false aOpts) :=
    by decide +kernel
  rw [hs] at hq
  obtain ⟨B,hB,rfl⟩ := pickFirst hq
  obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp hP
  have sw : ((B.map (mk true fOpts) ++ aPairs.map (mk false aOpts)).map FanoU2TwoSided.swapSlot)
        = B.map (mk false fOpts) ++ aPairs.map (mk true aOpts) := by
    simp [List.map_map,Function.comp_def,mk,FanoU2TwoSided.swapSlot] <;> rfl
  rw [sw] at hq
  obtain ⟨C,hC,rfl⟩ := fixedFront hq
  exact ⟨B,hB,C,hC,by simp [List.map_map,Function.comp_def,mk,FanoU2TwoSided.swapSlot] <;> rfl⟩

theorem physical_pairs {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E) :
    ∃ B ∈ combinations w axes, ∃ C ∈ combinations (m-4-2-w) aPairs,
      (∀ p ∈ B, Hit (fOpts p) H) ∧ (∀ p ∈ C, Hit (aOpts p) H) := by
  obtain ⟨P,hP,_,_,_,hit⟩ := FanoU2TwoSided.physical_part h
  obtain ⟨B,hB,C,hC,rfl⟩ := part_pairs hP
  have hits (b : Slot) (hb : b ∈ B.map (mk true fOpts) ++ C.map (mk false aOpts)) : Hit b.2 H := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_map_of_mem (f := Prod.snd) hb)
    exact hit i b.2 (by simpa [FanoU2TwoSided.domains] using
      (List.getElem?_eq_some_iff.mpr ⟨hi,e⟩))
  exact ⟨B,hB,C,hC,(fun p hp => hits _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))),
    (fun p hp => hits _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))⟩

theorem comb_subset {k : Nat} {L B : List Mask} (h : B ∈ combinations k L) : B ⊆ L := by
  induction L generalizing k B with
  | nil => cases k <;> simp [combinations] at h; subst B; simp
  | cons a xs ih =>
    cases k with
    | zero => simp [combinations] at h; subst B; simp
    | succ k =>
      rcases List.mem_append.mp h with hm|hm
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · simp
        · exact List.mem_cons_of_mem _ (ih hb hq)
      · exact fun x hx => List.mem_cons_of_mem _ (ih hm hx)

#print axioms physical_pairs
end ShanDenseSearch.FanoOneMissing
