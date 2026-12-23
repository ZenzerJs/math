import F2435Rep14C10
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
def p52 : FanoMRV.Plan := #[(3, #[0,0,0,0,2,10,0]),(9, #[3,0,6,7,0,0,0]),(13, #[0,0,4,5,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[8,0,0,0,0,0,0]),(13, #[0,0,9,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[11,0,13,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
theorem s14_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s14_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p53 : FanoMRV.Plan := #[(3, #[0,2,5,8,13,0,0]),(12, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,6,0,0,0,0,7]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,9,0,0,0,0,10]),(2, #[0,0,0,0,0,0,0]),(4, #[0,11,12,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,14,18,0]),(4, #[0,15,16,17,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[19,0,0,21,0,0,0]),(13, #[0,0,0,20,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[22,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q53 : FanoMRV.check 4 (block ps) p53 18 0 [8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q53
end ShanDenseSearch.Fano2435.Rep14
