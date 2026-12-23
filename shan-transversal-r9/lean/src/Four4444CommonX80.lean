import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen80 : generate model codes 3 80 [80] = r80 := by decide +kernel
theorem cover80 (W : List Nat) (h : W∈r80) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r80] at h
end OML.Four4444.Common
