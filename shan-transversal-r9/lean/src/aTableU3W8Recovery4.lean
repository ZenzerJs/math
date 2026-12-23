import U3W8RecoveryBase
namespace ShanDenseSearch
open ShanDenseSemantics
set_option maxHeartbeats 0 in
theorem aTableU3W8Recovery4_cert : (let p : Fin 8 := ⟨4, by decide⟩; rowCandidatesU3W8.all fun t => (fKey (axisMaskU3W9 p t) == fKey t)) = true := by decide +kernel
end ShanDenseSearch
