import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen40 : generate model codes 3 40 [40] = r40 := by decide +kernel
theorem cover40 (W : List Nat) (h : W∈r40) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r40] at h
end OML.Four4444.Common
