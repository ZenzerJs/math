import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen48 : generate model codes 3 48 [48] = r48 := by decide +kernel
theorem cover48 (W : List Nat) (h : W∈r48) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r48] at h
end OML.Four4444.Common
