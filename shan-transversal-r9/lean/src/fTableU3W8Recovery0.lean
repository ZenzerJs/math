import U3W8RecoveryBase
namespace ShanDenseSearch
open ShanDenseSemantics
set_option maxHeartbeats 0 in
theorem fTableU3W8Recovery0_cert : (let p : Fin 6 := ⟨0, by decide⟩; rowCandidatesU3W8.all fun t =>
    (fKey (fRename8 p t) == fRename8 p (fKey t)) &&
    (hasTwoOn FLabels (fRename8 p t) == hasTwoOn FLabels t)) = true := by decide +kernel
end ShanDenseSearch
