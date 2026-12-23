import F2435Rep18C13
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · exact s18_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_56 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_57 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p61 : FanoMRV.Plan := #[(2, #[0,0,2,0,11,17,0]),(4, #[0,0,0,3,5,8,0]),(15, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,7,0,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,9]),(8, #[0,0,0,0,10,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,12,13,14,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,15]),(3, #[0,16,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,18,19,22,0]),(15, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,20]),(3, #[0,21,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q61 : FanoMRV.check 4 (block ps) p61 18 0 [2116,578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q61
def p62 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,9,0]),(16, #[3,0,0,6,0,0,0]),(4, #[0,0,0,0,0,4,0]),(15, #[0,0,0,0,0,0,5]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,7,0]),(15, #[0,0,0,0,0,0,8]),(5, #[0,0,0,0,0,0,0]),(15, #[10,0,0,13,0,0,0]),(4, #[0,0,0,0,11,0,0]),(16, #[0,0,0,0,0,0,12]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,14,0,0]),(16, #[0,0,0,0,0,0,15]),(6, #[0,0,0,0,0,0,0])]
theorem q62 : FanoMRV.check 4 (block ps) p62 18 0 [4164,578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q62
theorem s18_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s18_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep18
