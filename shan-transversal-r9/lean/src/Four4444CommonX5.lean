import Four4444CommonDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem gen5 : generate model codes 3 5 [5] = r5 := by decide +kernel
theorem cover5 (W : List Nat) (h : W∈r5) : ∃ p, renames 7 model p=true ∧ images p W∈reps := by
  simp only [r5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,4,3,1,2,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,1,2,6,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,1,2,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,6,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,1,2,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,4,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,1,2,4,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,6,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,6,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,5,6,1,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,4,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,2,1,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,4,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,5,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,2,1,4,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,6,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,6,5,1,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,4,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,5,6,1,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,3,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,4,3],by decide +kernel,by decide +kernel⟩
end OML.Four4444.Common
