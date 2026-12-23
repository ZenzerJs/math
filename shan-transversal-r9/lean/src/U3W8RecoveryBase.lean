import ShanDenseFanoU3W9
namespace ShanDenseSearch
open ShanDenseSemantics

theorem fPerm8_seedU3W8 : ∀ p : Fin 6, (seedU3W9.map (fRename8 p)).isPerm seedU3W9 = true := by
  decide +kernel

def rowCandidatesU3W8 : List Mask := rowslotsU3W9.flatMap Prod.snd

def fTableU3W8 : Bool :=
  (List.finRange 6).all fun p => rowCandidatesU3W8.all fun t =>
    (fKey (fRename8 p t) == fRename8 p (fKey t)) &&
    (hasTwoOn FLabels (fRename8 p t) == hasTwoOn FLabels t)

def aTableU3W8 : Bool :=
  (List.finRange 8).all fun p => rowCandidatesU3W8.all fun t =>
    (fKey (axisMaskU3W9 p t) == fKey t)

end ShanDenseSearch
