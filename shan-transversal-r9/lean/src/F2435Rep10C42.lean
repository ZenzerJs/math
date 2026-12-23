import F2435Rep10C41
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_0 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 0 [1537,1538,1540,1544,1552,1568,1600] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_147 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_159 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [7,56,73,896,3200,12416,5376] 1600 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [7,56,73,896,3200,12416,5376] 1600 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep10
