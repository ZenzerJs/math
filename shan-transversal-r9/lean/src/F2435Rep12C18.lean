import F2435Rep12C17
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · exact s12_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_70 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p82 : FanoMRV.Plan := #[(10, #[2,0,0,0,7,12,0]),(14, #[0,0,0,0,3,5,0]),(4, #[0,0,0,0,4,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[8,0,0,0,0,10,0]),(4, #[0,0,0,0,9,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,11,0,0]),(3, #[0,0,0,0,0,0,0]),(14, #[13,0,0,0,15,0,0]),(4, #[0,0,0,0,14,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,16,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [1057,145,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1057,145,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
def p83 : FanoMRV.Plan := #[(10, #[2,0,0,0,5,10,0]),(12, #[0,0,0,3,0,0,0]),(4, #[0,4,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[6,0,0,0,0,8,0]),(3, #[0,0,0,0,7,0,0]),(4, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,9,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,11,0]),(9, #[0,0,0,0,0,0,0])]
theorem q83 : FanoMRV.check 4 (block ps) p83 18 0 [8225,145,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,145,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q83
end ShanDenseSearch.Fano2435.Rep12
