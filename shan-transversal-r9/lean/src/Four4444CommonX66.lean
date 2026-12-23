import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen66 : generate model codes 3 66 [66] = r66 := by decide +kernel
theorem cover66 (W : List Nat) (h : W∈r66) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r66] at h
end OML.Four4444.Common
