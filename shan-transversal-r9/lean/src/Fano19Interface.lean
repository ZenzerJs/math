import Fano18Physical

namespace ShanDenseSemantics.Fano19Physical
open Fano18Physical

/-- The nine outstanding Fano census rows after removing (24,2,3).
    Tuple order is (number of triples, pure A triples, mixed F-type triples). -/
def rest9 : List Profile :=
  [(24,2,4),(24,2,5),(24,2,6),(24,2,7),(24,3,5),
   (25,2,4),(25,2,5),(25,2,6),(25,2,7)]

def historical18 : List Profile := old16 ++ [(24,3,6),(25,3,6)]
def checked19 : List Profile := historical18 ++ [(24,2,3)]

theorem exact_lists :
    rest10 = (24,2,3) :: rest9 ∧ checked19.length = 19 ∧ rest9.length = 9 ∧
    (checked19 ++ rest9).Nodup ∧ (checked19 ++ rest9).Perm (old16 ++ rest12) := by
  refine ⟨rfl, rfl, rfl, by decide +kernel, ?_⟩
  exact List.isPerm_iff.mp (by decide +kernel)

/-- No unclassified 29th case: membership has exactly the split used in the older
    arithmetical census. This theorem is about a list of labels, not closure of any row. -/
theorem profile_split {m u w : Nat} (hm : m = 24 ∨ m = 25) (hu : 2 ≤ u)
    (hu' : u ≤ 5) (hw : w ≤ 9) (hc : m + 2*u ≤ 25+w) :
    (m,u,w) ∈ checked19 ∨ (m,u,w) ∈ rest9 := by
  have hm0 := Fano18Physical.cover hm hu hu' hw hc
  have h : (m,u,w) ∈ old16 ++ rest12 := List.mem_append.mpr hm0
  have hp := exact_lists.2.2.2.2
  exact List.mem_append.mp (hp.mem_iff.mpr h)

theorem rest10_of_243 {H243 : ∀ {H E : List Mask}, FanoSemanticRow 24 2 3 H E → False}
    (r : Rows rest9) : Rows rest10 := by
  intro m u w hm H E h
  rw [exact_lists.1] at hm
  rcases List.mem_cons.mp hm with h0 | ht
  · simp only [Prod.mk.injEq] at h0
    obtain ⟨rfl,rfl,rfl⟩ := h0
    exact H243 h
  · exact r m u w ht H E h

/-- Reusable replay combinator. A physical proof for any named row in an old
    list leaves exactly that list with the row erased. Only membership of the
    requested row is asserted, not any additional census exclusion. -/
theorem restoreRow {L : List Profile} (q : Profile)
    (done : ∀ H E, ¬FanoSemanticRow q.1 q.2.1 q.2.2 H E)
    (remain : Rows (L.erase q)) : Rows L := by
  intro m u w hL H E h
  rcases q with ⟨a,b,c⟩
  by_cases hh : (m,u,w) = (a,b,c)
  · cases hh
    exact done H E h
  · exact remain m u w ((List.mem_erase_of_ne hh).mpr hL) H E h

/-- Physical combination with one typed slot for the newly checked certificate.
   Fano19Kernel eliminates that slot by importing the complete numerical proof. -/
theorem relabelled_of_243
    (h243 : ∀ {H E : List Mask}, FanoSemanticRow 24 2 3 H E → False)
    (prior : Rows historical18)
    (r : Rows rest9) {H : List Mask}
    (hm : H.length = 24 ∨ H.length = 25) (p : FanoFourPattern H)
    (hn : H.Nodup) (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hnot : ¬HasFour H)
    (hc : RemainderBound 4 H) (hd : MinDegree H) : False := by
  have old : Rows old16 := fun m u w hh K E => prior m u w (List.mem_append_left _ hh) K E
  have hm24 : (24,3,6) ∈ historical18 := by decide +kernel
  have hm25 : (25,3,6) ∈ historical18 := by decide +kernel
  exact relabelled old (prior 24 3 6 hm24) (prior 25 3 6 hm25)
    (rest10_of_243 (H243 := h243) r) hm p hn ht hl hnot hc hd

#print axioms exact_lists
#print axioms restoreRow
#print axioms profile_split
#print axioms relabelled_of_243
end ShanDenseSemantics.Fano19Physical
