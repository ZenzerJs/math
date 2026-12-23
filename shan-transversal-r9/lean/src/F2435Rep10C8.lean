import F2435Rep10C7
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p30 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,14,0]),(4, #[0,3,7,0,0,11,0]),(12, #[0,0,0,4,0,0,6]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,8,0,0,10]),(9, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,12]),(8, #[0,0,0,13,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,15,16,0,0,17,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [4624,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
def p31 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,14,0]),(4, #[0,3,7,0,11,0,0]),(12, #[0,0,4,5,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,8,9,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,12]),(9, #[0,0,0,13,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,15,16,0,17,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [4640,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
theorem s10_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s10_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p34 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,13,16]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(10, #[5,0,11,0,0,0,0]),(4, #[0,0,0,6,0,8,0]),(16, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0]),(11, #[0,9,0,0,0,0,0]),(3, #[0,0,0,10,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,12,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[14,0,0,0,0,15,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,17]),(2, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,0,8,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(15, #[0,0,11,0,0,13,0]),(7, #[0,0,12,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(16, #[14,15,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [2081,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
end ShanDenseSearch.Fano2435.Rep10
