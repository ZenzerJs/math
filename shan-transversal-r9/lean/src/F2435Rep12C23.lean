import F2435Rep12C22
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1120,4640,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s12_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p99 : FanoMRV.Plan := #[(6, #[2,0,0,11,0,0,0]),(8, #[0,0,3,4,7,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,5,0,0,0]),(11, #[0,6,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,8,0,0]),(9, #[0,0,0,9,0,0,0]),(14, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(8, #[0,0,12,13,17,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,14,0,0,0,0]),(13, #[15,0,0,0,0,0,0]),(11, #[0,16,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,18,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q99 : FanoMRV.check 4 (block ps) p99 18 0 [8288,4640,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8288,4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q99
theorem s12_94 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · exact s12_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · exact s12_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep12
