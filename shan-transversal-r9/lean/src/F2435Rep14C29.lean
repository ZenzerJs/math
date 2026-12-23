import F2435Rep14C28
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_134 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_135 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s14_136 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_137 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s14_133 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s14_134 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p140 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,13]),(3, #[3,6,9,0,0,0,0]),(13, #[0,0,0,4,0,0,0]),(4, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[7,0,8,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,10,0]),(6, #[0,0,0,11,0,0,0]),(8, #[0,0,0,12,0,0,0]),(4, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,14,0]),(9, #[0,0,0,0,0,0,15]),(8, #[0,0,0,0,0,0,0])]
theorem q140 : FanoMRV.check 4 (block ps) p140 18 0 [138,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_140 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q140
def p141 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,13]),(3, #[3,6,10,0,0,0,0]),(9, #[0,0,0,4,0,0,0]),(4, #[0,5,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,7,0]),(6, #[0,0,0,8,0,0,0]),(12, #[0,0,0,9,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[11,12,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(12, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep14
