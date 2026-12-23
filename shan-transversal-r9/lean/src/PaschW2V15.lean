import PaschW2V15Last
import W2V15BFinal
namespace ShanDenseSemantics.PaschW2V15
open ShanDenseSearch

theorem bb_w2_v15_excluded {H D E : List Mask} (h : BBPhysical 24 3 2 15 H D E) : False := by
  obtain ⟨K,L,hp,he⟩ := PaschW2V15Last.reduce_to_last h (by decide)
  have hf : ([3073,4616] : List Mask) ⊆ K := by
    intro t ht
    exact hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)
  exact Pasch4616Cap15.exclude hp (by decide) hf

#print axioms bb_w2_v15_excluded
end ShanDenseSemantics.PaschW2V15
