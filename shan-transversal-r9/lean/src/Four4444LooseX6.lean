import Four4444LooseDefs
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Loose
theorem gen6 : generate model codes 3 6 [6] = r6 := by decide +kernel
theorem cover6 (W : List Nat) (h : W∈r6) : ∃ p, renames 6 model p=true ∧ images p W∈reps := by
  simp only [r6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,1,5,0,4,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,1,5,0,4,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,0,2,4],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,0,4,1,5,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,1,5,0,4,2],by decide +kernel,by decide +kernel⟩
  · exact ⟨[3,0,4,1,5,2],by decide +kernel,by decide +kernel⟩
end OML.Four4444.Loose
