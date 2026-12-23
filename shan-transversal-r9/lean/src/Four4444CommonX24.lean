import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen24 : generate model codes 3 24 [24] = r24 := by decide +kernel
theorem cover24 (W : List Nat) (h : W∈r24) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r24] at h
end OML.Four4444.Common
