import W1BOrbit
import W1BCase265_522
import W1BCase265_584
import W1BCase265_8202
import W1BCase265_8264
import W1BCase266_524
import W1BCase266_584
import W1BCase266_8204
import W1BCase266_8264
import W1BCase328_648
import W1BCase328_8328
namespace ShanDenseSemantics.W1D193B
theorem excludeD193F3080 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hr : 3080 ∈ H) : False := by
  have hf : fB ⊆ H := by
    intro t ht
    simpa only [List.mem_singleton.mp ht] using hr
  obtain ⟨R,hm,K,L,hp,hs,hx,hy⟩ := physicalB_ten h hf
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude265_522 hp hs hx hy
  · exact exclude265_584 hp hs hx hy
  · exact exclude265_8202 hp hs hx hy
  · exact exclude265_8264 hp hs hx hy
  · exact exclude266_524 hp hs hx hy
  · exact exclude266_584 hp hs hx hy
  · exact exclude266_8204 hp hs hx hy
  · exact exclude266_8264 hp hs hx hy
  · exact exclude328_648 hp hs hx hy
  · exact exclude328_8328 hp hs hx hy
#print axioms excludeD193F3080
end ShanDenseSemantics.W1D193B
