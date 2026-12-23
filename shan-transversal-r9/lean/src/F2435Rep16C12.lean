import F2435Rep16C11
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8288,8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q60
theorem s16_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · exact s16_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · exact s16_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s16_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · exact s16_55 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_56 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_57 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8464 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8464 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,4129,2336,1537,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p61 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(13, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(15, #[0,8,0,0,0,0,0]),(7, #[0,9,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q61 : FanoMRV.check 4 (block ps) p61 18 0 [2065,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q61
def p62 : FanoMRV.Plan := #[(2, #[0,2,6,10,0,0,0]),(4, #[0,0,3,4,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,5]),(16, #[0,0,0,0,0,0,0]),(4, #[0,7,0,8,0,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,9]),(16, #[0,0,0,0,0,0,0]),(4, #[0,11,13,0,0,0,0]),(13, #[0,0,0,0,0,0,12]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(10, #[0,0,0,0,0,0,0])]
theorem q62 : FanoMRV.check 4 (block ps) p62 18 0 [8209,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep16
