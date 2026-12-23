import Fano19Interface

namespace ShanDenseSemantics.Fano20Physical
open Fano18Physical Fano19Physical

def rest8 : List Profile := [(24,2,4),(24,2,5),(24,2,6),(24,2,7),
                             (25,2,4),(25,2,5),(25,2,6),(25,2,7)]
def checked20 : List Profile := checked19 ++ [(24,3,5)]

theorem exact_lists :
    rest9.erase (24,3,5) = rest8 ∧ checked20.length = 20 ∧ rest8.length = 8 ∧
    (checked20 ++ rest8).Nodup ∧ (checked20 ++ rest8).Perm (old16 ++ rest12) := by
  refine ⟨by decide +kernel, rfl, rfl, by decide +kernel, ?_⟩
  exact List.isPerm_iff.mp (by decide +kernel)

theorem remaining_rectangle {m u w : Nat} :
    (m,u,w) ∈ rest8 ↔ (m = 24 ∨ m = 25) ∧ u = 2 ∧ 4 ≤ w ∧ w ≤ 7 := by
  simp [rest8]
  omega

theorem complement_from_2435
    (h2435 : ∀ {H E : List Mask}, FanoSemanticRow 24 3 5 H E → False)
    (r : Rows rest8) : Rows rest9 := by
  apply restoreRow (q := (24,3,5)) (fun _ _ => h2435)
  rwa [exact_lists.1]

theorem witness_in_eight_of_two
    (h243 : ∀ {H E : List Mask}, FanoSemanticRow 24 2 3 H E → False)
    (h2435 : ∀ {H E : List Mask}, FanoSemanticRow 24 3 5 H E → False)
    (prior : Rows historical18) {H : List Mask}
    (hm : H.length = 24 ∨ H.length = 25) (p : FanoFourPattern H)
    (hn : H.Nodup) (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hnot : ¬HasFour H)
    (hc : RemainderBound 4 H) (hd : MinDegree H) :
    ∃ m u w, (m,u,w) ∈ rest8 ∧ ∃ K E, FanoSemanticRow m u w K E := by
  apply Classical.byContradiction
  intro no
  apply relabelled_of_243 h243 prior _ hm p hn ht hl hnot hc hd
  apply complement_from_2435 h2435
  intro m u w mem K E k
  exact no ⟨m,u,w,mem,K,E,k⟩

#print axioms exact_lists
#print axioms remaining_rectangle
#print axioms complement_from_2435
#print axioms witness_in_eight_of_two
end ShanDenseSemantics.Fano20Physical
