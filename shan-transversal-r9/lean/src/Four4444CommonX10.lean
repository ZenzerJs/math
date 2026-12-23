import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen10 : generate model codes 3 10 [10] = r10 := by decide +kernel
theorem cover10 (W : List Nat) (h : W∈r10) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp only [r10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨[0,5,6,4,3,1,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,4,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,5,6,1,2],by decide +kernel,by decide +kernel⟩
end OML.Four4444.Common
