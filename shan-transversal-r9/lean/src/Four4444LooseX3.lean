import Four4444LooseDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Loose
theorem gen3 : generate model codes 3 3 [3] = r3 := by decide +kernel
theorem cover3 (W : List Nat) (h : W∈r3) : ∃ p, renames 6 model p=true ∧ images p W∈reps := by
  simp only [r3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,1,5,0,4,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,0,4,1,5,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,1,5,0,4,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,0,4,1,5,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,0,4,1,5,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,0,2,3,5,4],by decide +kernel,by decide +kernel⟩
end OML.Four4444.Loose
