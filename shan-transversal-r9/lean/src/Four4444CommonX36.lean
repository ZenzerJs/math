import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen36 : generate model codes 3 36 [36] = r36 := by decide +kernel
theorem cover36 (W : List Nat) (h : W∈r36) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r36] at h
end OML.Four4444.Common
