import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen17 : generate model codes 3 17 [17] = r17 := by decide +kernel
theorem cover17 (W : List Nat) (h : W∈r17) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r17] at h
end OML.Four4444.Common
