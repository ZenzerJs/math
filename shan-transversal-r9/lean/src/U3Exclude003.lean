import U3Orbit003
import U3Case266_524
import U3Case266_584
import U3Case266_8204
import U3Case266_8264
import U3Case328_648
import U3Case328_8328
namespace ShanDenseSemantics.PaschU3Pivot
theorem exclude003 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E) (hf : f003 ⊆ H) : False := by
  obtain ⟨R,mem,K,L,hp,hf',ha,hb⟩ := physical003_six h hf
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude266_524 hp hf' ha hb
  · exact exclude266_584 hp hf' ha hb
  · exact exclude266_8204 hp hf' ha hb
  · exact exclude266_8264 hp hf' ha hb
  · exact exclude328_648 hp hf' ha hb
  · exact exclude328_8328 hp hf' ha hb
#print axioms exclude003
end ShanDenseSemantics.PaschU3Pivot
