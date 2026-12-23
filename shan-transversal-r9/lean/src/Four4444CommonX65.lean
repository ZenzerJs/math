import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen65 : generate model codes 3 65 [65] = r65 := by decide +kernel
theorem cover65 (W : List Nat) (h : W∈r65) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r65] at h
end OML.Four4444.Common
