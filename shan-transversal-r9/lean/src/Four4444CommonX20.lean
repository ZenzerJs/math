import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen20 : generate model codes 3 20 [20] = r20 := by decide +kernel
theorem cover20 (W : List Nat) (h : W∈r20) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r20] at h
end OML.Four4444.Common
