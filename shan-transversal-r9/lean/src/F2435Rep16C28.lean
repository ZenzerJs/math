import F2435Rep16C27
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_130 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_131 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s16_132 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_133 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s16_129 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s16_130 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p136 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,12]),(3, #[3,6,8,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(2, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,7,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[9,11,0,0,0,0,0]),(4, #[0,10,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,13,0]),(9, #[0,0,0,0,0,0,14]),(8, #[0,0,0,0,0,0,0])]
theorem q136 : FanoMRV.check 4 (block ps) p136 18 0 [138,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_136 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q136
def p137 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,12]),(3, #[3,6,10,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(2, #[0,5,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[7,0,9,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,11,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep16
