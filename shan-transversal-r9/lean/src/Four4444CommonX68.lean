import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen68 : generate model codes 3 68 [68] = r68 := by decide +kernel
theorem cover68 (W : List Nat) (h : W∈r68) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r68] at h
end OML.Four4444.Common
