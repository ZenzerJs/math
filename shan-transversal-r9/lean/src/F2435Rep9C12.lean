import F2435Rep9C11
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_54 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · exact s9_55 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
theorem s9_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s9_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_53 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p57 : FanoMRV.Plan := #[(4, #[0,2,6,10,16,0,0]),(13, #[3,0,0,5,0,0,0]),(8, #[0,0,0,0,0,4,0]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[7,0,0,9,0,0,0]),(12, #[0,0,0,0,0,8,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[11,0,0,14,0,0,0]),(8, #[0,12,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,15,0,0,0]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,18,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [145,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
def p58 : FanoMRV.Plan := #[(4, #[0,2,8,14,0,0,0]),(13, #[3,0,0,6,0,0,0]),(2, #[0,4,0,5,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(9, #[9,0,0,12,0,0,0]),(2, #[0,0,10,11,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,15,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q58 : FanoMRV.check 4 (block ps) p58 18 0 [273,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep9
