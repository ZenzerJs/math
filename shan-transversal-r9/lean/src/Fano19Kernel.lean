import Fano19Interface
import Fano2423Closed

namespace ShanDenseSemantics.Fano19Physical
/-- Exact adapter for an older geometric interface that already internally
    discharges its sixteen historical rows and asks for only the twelve-row complement. -/
theorem residual12 (p24 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E)
    (p25 : ∀ H E, ¬FanoSemanticRow 25 3 6 H E)
    (r : Fano18Physical.Rows rest9) : Fano18Physical.Rows Fano18Physical.rest12 :=
  Fano18Physical.rest12_of_rows p24 p25
    (rest10_of_243 (H243 := @fano2423_excluded) r)

/-- The exact order in fanoResidual11_literal in physical17. -/
def historicalResidual11 : List Fano18Physical.Profile := [
  (24,2,3),(24,2,4),(24,2,5),(24,2,6),(24,2,7),(24,3,5),
  (24,3,6),(25,2,4),(25,2,5),(25,2,6),(25,2,7)]

/-- Exact adapter to the 17-case geometry assembly. Only the other established
    (24,3,6) endpoint and nine remaining rows are arguments. -/
theorem residual11 (p24 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E)
    (r : Fano18Physical.Rows rest9) : Fano18Physical.Rows historicalResidual11 := by
  apply restoreRow (q := (24,3,6)) p24
  have eq : historicalResidual11.erase (24,3,6) = Fano18Physical.rest10 := by decide +kernel
  rw [eq]
  exact rest10_of_243 (H243 := @fano2423_excluded) r

/-- Physical Fano case split, with the entire actual (24,2,3) certificate imported.
    `prior` is still an explicit replay requirement: this is not a global Fano exclusion. -/
theorem relabelled (prior : Fano18Physical.Rows historical18)
    (r : Fano18Physical.Rows rest9) {H : List Mask}
    (hm : H.length = 24 ∨ H.length = 25) (p : FanoFourPattern H)
    (hn : H.Nodup) (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hnot : ¬HasFour H)
    (hc : RemainderBound 4 H) (hd : MinDegree H) : False :=
  relabelled_of_243 (@fano2423_excluded) prior r hm p hn ht hl hnot hc hd

/-- A hypothetical surviving original Fano-pattern obstruction forces at least one
    concrete normalized physical witness among the nine indexed rows. It does not
    claim that a witness actually exists or that all nine must each be checked by search. -/
theorem witness_in_nine (prior : Fano18Physical.Rows historical18) {H : List Mask}
    (hm : H.length = 24 ∨ H.length = 25) (p : FanoFourPattern H)
    (hn : H.Nodup) (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hnot : ¬HasFour H)
    (hc : RemainderBound 4 H) (hd : MinDegree H) :
    ∃ m u w, (m,u,w) ∈ rest9 ∧ ∃ K E, FanoSemanticRow m u w K E := by
  apply Classical.byContradiction
  intro no
  apply relabelled prior _ hm p hn ht hl hnot hc hd
  intro m u w mem K E k
  exact no ⟨m,u,w,mem,K,E,k⟩

#print axioms witness_in_nine
#print axioms residual11
#print axioms residual12
#print relabelled
#print axioms relabelled
end ShanDenseSemantics.Fano19Physical
