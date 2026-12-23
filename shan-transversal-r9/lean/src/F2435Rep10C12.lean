import F2435Rep10C11
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p50 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(13, #[0,0,3,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,13,0]),(7, #[0,0,12,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(15, #[14,15,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q50 : FanoMRV.check 4 (block ps) p50 18 0 [2065,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q50
def p51 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(13, #[0,0,3,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,16,0]),(2, #[0,12,14,0,0,0,0]),(12, #[0,0,0,0,13,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,15,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,17,19,0,0,0,0]),(12, #[0,0,0,0,18,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,20,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [4113,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
def p52 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,8,13]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(3, #[5,7,0,0,0,0,0]),(4, #[0,0,6,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(12, #[9,0,0,0,0,11,0]),(4, #[0,0,0,10,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,12,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [8209,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
theorem s10_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 145 = false := by decide +kernel
    simp [err] at ha
  · exact s10_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s10_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p54 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,4,0,0,0]),(9, #[5,0,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q54 : FanoMRV.check 4 (block ps) p54 18 0 [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q54
def p55 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,4,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep10
