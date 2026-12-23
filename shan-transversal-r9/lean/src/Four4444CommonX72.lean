import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen72 : generate model codes 3 72 [72] = r72 := by decide +kernel
theorem cover72 (W : List Nat) (h : W∈r72) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r72] at h
end OML.Four4444.Common
