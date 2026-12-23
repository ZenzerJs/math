import F2435Rep9C9
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p45 : FanoMRV.Plan := #[(4, #[0,2,6,10,0,0,0]),(13, #[0,0,0,3,0,0,5]),(14, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,7,0,0,9]),(10, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(16, #[0,0,0,11,0,0,17]),(15, #[12,0,0,0,15,0,16]),(3, #[13,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [273,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
def p46 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(13, #[0,0,3,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,13,0]),(7, #[0,0,12,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(15, #[14,16,0,0,0,0,0]),(4, #[15,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,17,18,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q46 : FanoMRV.check 4 (block ps) p46 18 0 [2065,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q46
def p47 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(13, #[0,0,3,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,13,0]),(4, #[12,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,14,16,0,0,0,0]),(4, #[0,15,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,17,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q47 : FanoMRV.check 4 (block ps) p47 18 0 [4113,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q47
def p48 : FanoMRV.Plan := #[(4, #[0,2,6,10,0,0,0]),(13, #[0,0,0,3,0,0,5]),(14, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,7,0,0,9]),(10, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,11,0,0,17]),(3, #[12,0,0,0,0,0,0]),(15, #[13,15,0,0,16,0,0]),(9, #[0,0,0,0,0,0,14]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q48 : FanoMRV.check 4 (block ps) p48 18 0 [8209,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q48
theorem s9_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 145 = false := by decide +kernel
    simp [err] at ha
  · exact s9_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s9_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep9
