import U4W8RecoveryBase
namespace ShanDenseSearch
open ShanDenseSemantics
set_option maxHeartbeats 0 in
theorem fTable8_recovery_5 : (let p : Fin 6 := ⟨5, by decide⟩; rowCandidatesU4.all fun t =>
    (fKey (fRename8 p t) == fRename8 p (fKey t)) &&
    (hasTwoOn FLabels (fRename8 p t) == hasTwoOn FLabels t)) = true := by
  decide +kernel
end ShanDenseSearch
