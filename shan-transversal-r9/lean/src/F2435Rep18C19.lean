import F2435Rep18C18
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_75 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_76 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s18_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p82 : FanoMRV.Plan := #[(2, #[0,0,2,9,0,14,0]),(4, #[0,0,0,3,6,7,0]),(16, #[0,0,0,0,0,0,4]),(13, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(9, #[0,0,0,0,0,0,0]),(15, #[10,0,0,0,0,12,0]),(4, #[0,0,0,0,11,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,13,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[15,0,0,0,0,18,0]),(15, #[0,0,0,0,0,16,0]),(4, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[19,0,0,0,0,0,0]),(9, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [2116,578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
def p83 : FanoMRV.Plan := #[(2, #[0,0,0,2,0,11,0]),(16, #[3,0,0,7,0,0,0]),(15, #[0,0,0,0,4,0,0]),(4, #[0,0,0,0,0,5,0]),(3, #[0,6,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,8,0]),(15, #[0,0,0,0,9,0,0]),(3, #[0,10,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[12,0,0,0,14,0,0]),(15, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q83 : FanoMRV.check 4 (block ps) p83 18 0 [4164,578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q83
theorem s18_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s18_82 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_83 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep18
