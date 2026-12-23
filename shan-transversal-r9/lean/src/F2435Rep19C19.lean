import F2435Rep19C18
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q84 : FanoMRV.check 4 (block ps) p84 18 0 [2576,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q84
theorem s19_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s19_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_79 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_84 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
theorem s19_0 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 0 [1537,1538,1540,1544,1552,1568,1600] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s19_1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_73 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [7,56,73,896,3200,12416,5376] 1600 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [7,56,73,896,3200,12416,5376] 1600 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep19
