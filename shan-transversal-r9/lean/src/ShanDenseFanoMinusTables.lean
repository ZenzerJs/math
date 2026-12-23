import ShanDenseTriangleCorrections

namespace ShanDenseSemantics
namespace FanoMinus

def base5 : List Mask := [12416,5376,10496,9728,6656]
def base6 : List Mask := [3200,12416,5376,10496,9728,6656]
def pairSeed : List Mask := [448,1600]

def core8 : List Label := [6,7,8,9,10,11,12,13]

def raw8 : List Mask :=
  (triangleKeys core8).map fun (a,b,c) => encodeLabels [a,b,c]

def joinOne (a b : Mask) : Bool := !disjointB a b && linearPairB a b

def cand8 : List Mask := raw8.filter (fun t => pairSeed.all (joinOne t))

def grow : List Mask → Nat → List Mask → List (List Mask)
  | [], 0, A => [A]
  | [], _+1, _ => []
  | _::_, 0, A => [A]
  | x::xs, n+1, A => grow xs (n+1) A ++
      (if A.all (joinOne x) then grow xs n (x::A) else [])

def fiveRows : List (List Mask) := grow cand8 3 pairSeed
def sixRows : List (List Mask) := grow cand8 4 pairSeed

def rowPerm (L : List Label) (i : Label) : Label := (L[i.val]?).getD 0

def checkIso (B : List Mask) (R : List Mask) (L : List Label) : Bool :=
  decide (L.Nodup ∧ L.length = 14) && (R.isPerm (B.map (renameMask (rowPerm L))))

def fiveCert : List (List Label) := [
  [0,1,2,3,4,5,11,12,6,13,7,9,8,10],
  [0,1,2,3,4,5,12,11,6,13,7,9,8,10],
  [0,1,2,3,4,5,11,13,6,12,7,9,8,10],
  [0,1,2,3,4,5,13,11,6,12,7,9,8,10],
  [0,1,2,3,4,5,12,13,6,11,7,9,8,10],
  [0,1,2,3,4,5,13,12,6,11,7,9,8,10],
  [0,1,2,3,4,5,11,12,6,13,7,10,8,9],
  [0,1,2,3,4,5,12,11,6,13,7,10,8,9],
  [0,1,2,3,4,5,11,12,6,13,8,9,7,10],
  [0,1,2,3,4,5,11,13,6,12,8,10,7,9],
  [0,1,2,3,4,5,12,11,6,13,8,9,7,10],
  [0,1,2,3,4,5,12,13,6,11,8,10,7,9],
  [0,1,2,3,4,5,11,13,6,12,7,10,8,9],
  [0,1,2,3,4,5,13,11,6,12,7,10,8,9],
  [0,1,2,3,4,5,11,13,6,12,8,9,7,10],
  [0,1,2,3,4,5,11,12,6,13,8,10,7,9],
  [0,1,2,3,4,5,13,11,6,12,8,9,7,10],
  [0,1,2,3,4,5,13,12,6,11,8,10,7,9],
  [0,1,2,3,4,5,12,13,6,11,7,10,8,9],
  [0,1,2,3,4,5,13,12,6,11,7,10,8,9],
  [0,1,2,3,4,5,12,13,6,11,8,9,7,10],
  [0,1,2,3,4,5,12,11,6,13,8,10,7,9],
  [0,1,2,3,4,5,13,12,6,11,8,9,7,10],
  [0,1,2,3,4,5,13,11,6,12,8,10,7,9],
  [0,1,2,3,4,5,11,7,9,12,10,13,6,8],
  [0,1,2,3,4,5,11,7,9,13,10,12,6,8],
  [0,1,2,3,4,5,11,9,7,12,8,13,6,10],
  [0,1,2,3,4,5,11,12,7,9,8,10,6,13],
  [0,1,2,3,4,5,11,9,7,13,8,12,6,10],
  [0,1,2,3,4,5,11,13,7,9,8,10,6,12],
  [0,1,2,3,4,5,11,12,7,10,8,9,6,13],
  [0,1,2,3,4,5,11,10,7,12,8,13,6,9],
  [0,1,2,3,4,5,11,8,9,12,10,13,6,7],
  [0,1,2,3,4,5,11,13,7,10,8,9,6,12],
  [0,1,2,3,4,5,11,10,7,13,8,12,6,9],
  [0,1,2,3,4,5,11,8,9,13,10,12,6,7],
  [0,1,2,3,4,5,12,7,9,11,10,13,6,8],
  [0,1,2,3,4,5,12,7,9,13,10,11,6,8],
  [0,1,2,3,4,5,12,9,7,11,8,13,6,10],
  [0,1,2,3,4,5,12,11,7,9,8,10,6,13],
  [0,1,2,3,4,5,12,9,7,13,8,11,6,10],
  [0,1,2,3,4,5,12,13,7,9,8,10,6,11],
  [0,1,2,3,4,5,12,11,7,10,8,9,6,13],
  [0,1,2,3,4,5,12,10,7,11,8,13,6,9],
  [0,1,2,3,4,5,12,8,9,11,10,13,6,7],
  [0,1,2,3,4,5,12,13,7,10,8,9,6,11],
  [0,1,2,3,4,5,12,10,7,13,8,11,6,9],
  [0,1,2,3,4,5,12,8,9,13,10,11,6,7],
  [0,1,2,3,4,5,13,7,9,11,10,12,6,8],
  [0,1,2,3,4,5,13,7,9,12,10,11,6,8],
  [0,1,2,3,4,5,13,9,7,11,8,12,6,10],
  [0,1,2,3,4,5,13,11,7,9,8,10,6,12],
  [0,1,2,3,4,5,13,9,7,12,8,11,6,10],
  [0,1,2,3,4,5,13,12,7,9,8,10,6,11],
  [0,1,2,3,4,5,13,11,7,10,8,9,6,12],
  [0,1,2,3,4,5,13,10,7,11,8,12,6,9],
  [0,1,2,3,4,5,13,8,9,11,10,12,6,7],
  [0,1,2,3,4,5,13,12,7,10,8,9,6,11],
  [0,1,2,3,4,5,13,10,7,12,8,11,6,9],
  [0,1,2,3,4,5,13,8,9,12,10,11,6,7]
]
def sixCert : List (List Label) := [
  [0,1,2,3,4,5,11,6,12,13,7,8,10,9],
  [0,1,2,3,4,5,12,6,11,13,7,8,10,9],
  [0,1,2,3,4,5,11,6,12,13,7,8,9,10],
  [0,1,2,3,4,5,13,6,11,12,7,8,10,9],
  [0,1,2,3,4,5,12,6,11,13,7,8,9,10],
  [0,1,2,3,4,5,13,6,11,12,7,8,9,10],
  [0,1,2,3,4,5,11,7,9,12,6,8,10,13],
  [0,1,2,3,4,5,11,7,9,13,6,8,10,12],
  [0,1,2,3,4,5,11,7,10,12,6,8,9,13],
  [0,1,2,3,4,5,11,8,9,12,6,7,10,13],
  [0,1,2,3,4,5,11,8,10,13,6,7,9,12],
  [0,1,2,3,4,5,11,7,10,13,6,8,9,12],
  [0,1,2,3,4,5,11,8,9,13,6,7,10,12],
  [0,1,2,3,4,5,11,8,10,12,6,7,9,13],
  [0,1,2,3,4,5,12,7,9,11,6,8,10,13],
  [0,1,2,3,4,5,12,7,9,13,6,8,10,11],
  [0,1,2,3,4,5,12,7,10,11,6,8,9,13],
  [0,1,2,3,4,5,12,8,9,11,6,7,10,13],
  [0,1,2,3,4,5,12,8,10,13,6,7,9,11],
  [0,1,2,3,4,5,12,7,10,13,6,8,9,11],
  [0,1,2,3,4,5,12,8,9,13,6,7,10,11],
  [0,1,2,3,4,5,12,8,10,11,6,7,9,13],
  [0,1,2,3,4,5,13,7,9,11,6,8,10,12],
  [0,1,2,3,4,5,13,7,9,12,6,8,10,11],
  [0,1,2,3,4,5,13,7,10,11,6,8,9,12],
  [0,1,2,3,4,5,13,8,9,11,6,7,10,12],
  [0,1,2,3,4,5,13,8,10,12,6,7,9,11],
  [0,1,2,3,4,5,13,7,10,12,6,8,9,11],
  [0,1,2,3,4,5,13,8,9,12,6,7,10,11],
  [0,1,2,3,4,5,13,8,10,11,6,7,9,12]
]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem five_exact60 :
    fiveRows.length = 60 ∧ fiveCert.length = 60 ∧
      (fiveRows.zipWith (checkIso base5) fiveCert).all id = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem six_exact30 :
    sixRows.length = 30 ∧ sixCert.length = 30 ∧
      (sixRows.zipWith (checkIso base6) sixCert).all id = true := by decide +kernel

theorem zipAll_extract {α β : Type} (A : List α) (B : List β) (c : α → β → Bool)
    (hLen : A.length = B.length) (hOK : (A.zipWith c B).all id = true) {x : α} (hX : x ∈ A) :
    ∃ y ∈ B, c x y = true := by
  induction A generalizing B with
  | nil => simp at hX
  | cons a A ih =>
      cases B with
      | nil => simp at hLen
      | cons b B =>
          have hstep : (c a b && (A.zipWith c B).all id) = true := hOK
          obtain ⟨ha,hrest⟩ := Bool.and_eq_true_iff.mp hstep
          rcases List.mem_cons.mp hX with rfl | hX
          · exact ⟨b,List.mem_cons_self,ha⟩
          · have hLen' : A.length = B.length := by simp at hLen; exact hLen
            obtain ⟨y,hy,hY⟩ := ih B hLen' hrest hX
            exact ⟨y,List.mem_cons_of_mem _ hy,hY⟩

theorem rowPerm_bijection {L : List Label} (hL : L.length = 14) (hN : L.Nodup) :
    Function.Injective (rowPerm L) ∧ Function.Surjective (rowPerm L) := by
  obtain ⟨f,hfi,hfs,hf⟩ := role_map_assoc hL hN
  have hh : rowPerm L = f := by
    funext j
    unfold rowPerm
    have hJ : j.val < L.length := by rw [hL]; exact j.isLt
    rw [List.getElem?_eq_getElem hJ]
    exact (hf j).symm
  rw [hh]
  exact ⟨hfi,hfs⟩

theorem five_row_iso {R : List Mask} (h : R ∈ fiveRows) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      (R.Perm (base5.map (renameMask f))) ∧ ∀ p : Label, p.val < 6 → f p = p := by
  obtain ⟨L,hL,hOK⟩ := zipAll_extract fiveRows fiveCert (checkIso base5)
    (five_exact60.1.trans five_exact60.2.1.symm) five_exact60.2.2 h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hOK
  have hshape : L.Nodup ∧ L.length = 14 := of_decide_eq_true h₁
  obtain ⟨hi,hs⟩ := rowPerm_bijection hshape.2 hshape.1
  refine ⟨rowPerm L,hi,hs,List.isPerm_iff.mp h₂,?_⟩
  have hfix : fiveCert.all (fun L => (List.finRange 14).all
      (fun p => decide (p.val < 6 → rowPerm L p = p))) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hfix L hL) p (List.mem_finRange p)) hp

theorem six_row_iso {R : List Mask} (h : R ∈ sixRows) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      (R.Perm (base6.map (renameMask f))) ∧ ∀ p : Label, p.val < 6 → f p = p := by
  obtain ⟨L,hL,hOK⟩ := zipAll_extract sixRows sixCert (checkIso base6)
    (six_exact30.1.trans six_exact30.2.1.symm) six_exact30.2.2 h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hOK
  have hshape : L.Nodup ∧ L.length = 14 := of_decide_eq_true h₁
  obtain ⟨hi,hs⟩ := rowPerm_bijection hshape.2 hshape.1
  refine ⟨rowPerm L,hi,hs,List.isPerm_iff.mp h₂,?_⟩
  have hfix : sixCert.all (fun L => (List.finRange 14).all
      (fun p => decide (p.val < 6 → rowPerm L p = p))) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hfix L hL) p (List.mem_finRange p)) hp

#print axioms five_exact60
#print axioms six_exact30
#print axioms five_row_iso
#print axioms six_row_iso
end FanoMinus
end ShanDenseSemantics
