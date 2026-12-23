import W1S193Orbit
import W1S193Pair0
import W1S193Pair1
import W1S193Pair2
import W1S193Pair3
import W1S193Pair4
import W1S193Pair5
import W1S193Pair6
import W1S193Pair7
import W1S193Pair8
import W1S193Pair9
import W1S193Pair10
import W1S193Pair11
namespace ShanDenseSemantics.PaschW1S193
open ShanDenseSearch
theorem exclude_193_3073 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hr : 3073 ∈ H) : False := by
  obtain ⟨K,L,hp,ho,ha⟩ := normalize0 h hr
  have hf : f003 ⊆ K := by simpa [f003,List.cons_subset] using And.intro ho ha
  obtain ⟨R,mem,K',E',hp',hf',ha',hb'⟩ := physical_to_pairs hp hf
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case0 hp' hf' ha' hb'
  · exact case1 hp' hf' ha' hb'
  · exact case2 hp' hf' ha' hb'
  · exact case3 hp' hf' ha' hb'
  · exact case4 hp' hf' ha' hb'
  · exact case5 hp' hf' ha' hb'
  · exact case6 hp' hf' ha' hb'
  · exact case7 hp' hf' ha' hb'
  · exact case8 hp' hf' ha' hb'
  · exact case9 hp' hf' ha' hb'
  · exact case10 hp' hf' ha' hb'
  · exact case11 hp' hf' ha' hb'
#print axioms exclude_193_3073
end ShanDenseSemantics.PaschW1S193
