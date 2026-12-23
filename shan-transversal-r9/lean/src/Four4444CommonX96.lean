import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen96 : generate model codes 3 96 [96] = r96 := by decide +kernel
theorem cover96 (W : List Nat) (h : W∈r96) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r96] at h
end OML.Four4444.Common
