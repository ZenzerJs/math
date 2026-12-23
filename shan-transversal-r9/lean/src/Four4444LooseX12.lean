import Four4444LooseDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Loose
theorem gen12 : generate model codes 3 12 [12] = r12 := by decide +kernel
theorem cover12 (W : List Nat) (h : W∈r12) : ∃ p, renames 6 model p=true ∧ images p W∈reps := by
  simp [r12] at h
end OML.Four4444.Loose
