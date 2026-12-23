import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen33 : generate model codes 3 33 [33] = r33 := by decide +kernel
theorem cover33 (W : List Nat) (h : W∈r33) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r33] at h
end OML.Four4444.Common
