import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen18 : generate model codes 3 18 [18] = r18 := by decide +kernel
theorem cover18 (W : List Nat) (h : W∈r18) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp [r18] at h
end OML.Four4444.Common
