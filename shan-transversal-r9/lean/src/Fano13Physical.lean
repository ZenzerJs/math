import FanoU2TwoSided
import Fano2423OrbitSound
import GeneralFanoRename

namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound)
open FanoU2TwoSided (domains physical_part allParts splitA swapSlot)

def fAxes : List Mask := [2304,8448,1536,2560,4608,8704,9216,6144,10240]
def aAxes : List Mask := FanoMRV.aPairs
def optsF (p : Mask) : List Mask := ALabels.map (fun x => p ||| (1 <<< x))
def optsA (p : Mask) : List Mask := FLabels.map (fun x => p ||| (1 <<< x))
def tagF (p : Mask) : Slot := (true, optsF p)
def tagA (p : Mask) : Slot := (false, optsA p)

def choose (k : Nat) (xs : List α) : List (List α) :=
  match xs, k with
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: as, n + 1 => (choose n as).map (a :: ·) ++ choose (n+1) as

theorem choose_spec {xs l : List α} {k : Nat} : l ∈ choose k xs ↔ l.Sublist xs ∧ l.length = k := by
  induction xs generalizing l k with
  | nil => cases l <;> cases k <;> simp [choose]
  | cons a as ih =>
    cases k with
    | zero => cases l <;> simp [choose]
    | succ n =>
      constructor
      · intro hm
        simp only [choose,List.mem_append] at hm
        rcases hm with h|h
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
          obtain ⟨hy,hyn⟩ := ih.mp hy
          exact ⟨hy.cons_cons _,by simpa using hyn⟩
        · obtain ⟨hy,hyn⟩ := ih.mp h
          exact ⟨hy.cons _,hyn⟩
      · rintro ⟨hs,hl⟩
        simp only [choose,List.mem_append]
        cases hs with
        | cons _ hb => exact .inr (ih.mpr ⟨hb,hl⟩)
        | cons_cons _ hb =>
          exact .inl (List.mem_map.mpr ⟨_,ih.mpr ⟨hb,by simpa using hl⟩,rfl⟩)

theorem split_front {α : Type} (M : α → List Mask) (xs : List α) (tail : List Slot)
    (ht : ∀ t ∈ tail, t.1 = false) (k : Nat) :
    splitF (xs.map (fun x => (true, M x)) ++ tail) k =
      (choose k xs).map (fun ys => ys.map (fun x => (true, M x)) ++ tail) := by
  have fixed : ∀ (tail : List Slot), (∀ t ∈ tail, t.1 = false) → ∀ k,
      splitF tail k = if k = 0 then [tail] else [] := by
    intro t h k
    induction t with
    | nil => cases k <;> rfl
    | cons a t ih =>
      obtain ⟨f,o⟩ := a
      have hf := h (f,o) (by simp)
      simp only at hf
      subst f
      have h' : ∀ x ∈ t, x.1 = false := fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases k <;> simp [splitF,ih h']
  induction xs generalizing k with
  | nil => cases k <;> simp [choose,fixed tail ht]
  | cons a l ih =>
    cases k with
    | zero => simpa [choose,splitF] using ih 0
    | succ k =>
      simp [choose,splitF,ih,List.map_append,List.map_map,Function.comp_def]

theorem split_tail {α : Type} (M : α → List Mask) (xs : List α) (head : List Slot)
    (ht : ∀ t ∈ head, t.1 = false) (k : Nat) :
    splitF (head ++ xs.map (fun x => (true, M x))) k =
      (choose k xs).map (fun ys => head ++ ys.map (fun x => (true, M x))) := by
  induction head with
  | nil => simpa using split_front M xs [] (by simp) k
  | cons a head ih =>
    obtain ⟨f,o⟩ := a
    have hf := ht (f,o) (by simp)
    simp only at hf
    subst f
    have h' : ∀ x ∈ head, x.1 = false := fun x hx => ht x (List.mem_cons_of_mem _ hx)
    simp [splitF,ih h',List.map_map,Function.comp_def]

theorem slots_eq : FanoU2TwoSided.slots = fAxes.map tagF ++ aAxes.map tagA := by decide +kernel

theorem parts_factor (m w : Nat) :
    allParts m w =
      (choose w fAxes).flatMap fun B =>
        (choose (m - 4 - 2 - w) aAxes).map fun A => B.map tagF ++ A.map tagA := by
  have h1 := split_front optsF fAxes (aAxes.map tagA)
    (by intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl) w
  have h2 (B : List Mask) : splitA (B.map tagF ++ aAxes.map tagA) (m-4-2-w) =
      (choose (m-4-2-w) aAxes).map (fun A => B.map tagF ++ A.map tagA) := by
    unfold splitA
    simp only [List.map_append,List.map_map,Function.comp_def,tagF,tagA,swapSlot,Bool.not_true,Bool.not_false]
    rw [split_tail optsA aAxes (B.map fun x => (false,optsF x)) (by simp)]
    simp only [Function.comp_def,swapSlot,List.map_map,List.map_append,Bool.not_false,Bool.not_true]
    rfl
  unfold allParts
  rw [slots_eq]
  change (splitF (fAxes.map (fun a => (true,optsF a)) ++ aAxes.map tagA) w).flatMap _ = _
  rw [h1,List.flatMap_map]
  change (choose w fAxes).flatMap (fun B => splitA (B.map tagF ++ aAxes.map tagA) (m-4-2-w)) = _
  simp only [h2]

def Hits (B A H : List Mask) : Prop :=
  (∀ b ∈ B, ∃ t ∈ optsF b, t ∈ H) ∧ (∀ a ∈ A, ∃ t ∈ optsA a, t ∈ H)

theorem physical_chosen {m w q a : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (hs : m - 4 - 2 - w = a) (hq : q ≤ w) :
    ∃ B ∈ choose q fAxes, ∃ A ∈ choose a aAxes, Hits B A H := by
  obtain ⟨P,hP,_,_,_,hit⟩ := physical_part h
  rw [parts_factor,hs] at hP
  obtain ⟨C,hC,hA⟩ := List.mem_flatMap.mp hP
  obtain ⟨A,hAm,rfl⟩ := List.mem_map.mp hA
  have optHits (z : Slot) (hz : z ∈ C.map tagF ++ A.map tagA) :
      ∃ t ∈ z.2, t ∈ H := by
    obtain ⟨d,hd⟩ := List.getElem?_of_mem (List.mem_map.mpr ⟨z,hz,rfl⟩ :
      z.2 ∈ (C.map tagF ++ A.map tagA).map Prod.snd)
    exact hit d z.2 (by simpa [domains] using hd)
  let B := C.take q
  have bt : B.Sublist C := List.take_sublist ..
  have hC' := choose_spec.mp hC
  have hb : B ∈ choose q fAxes := choose_spec.mpr ⟨bt.trans hC'.1, by simp [B,hC'.2,Nat.min_eq_left hq]⟩
  refine ⟨B,hb,A,hAm,?_,?_⟩
  · intro b hm
    exact optHits (tagF b) (List.mem_append_left _ (List.mem_map.mpr ⟨b,bt.subset hm,rfl⟩))
  · intro a ha
    exact optHits (tagA a) (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

#print axioms physical_chosen
end ShanDenseSearch.Fano13
