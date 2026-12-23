import F2435Rep15C10
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 145 = false := by decide +kernel
    simp [err] at ha
  · exact s15_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s15_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p53 : FanoMRV.Plan := #[(9, #[2,0,7,8,0,0,9]),(12, #[0,3,0,0,0,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,6]),(7, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,10]),(10, #[0,0,0,0,0,0,0])]
theorem q53 : FanoMRV.check 4 (block ps) p53 18 0 [145,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q53
def p55 : FanoMRV.Plan := #[(14, #[0,0,0,2,0,0,8]),(9, #[3,0,0,5,0,0,0]),(13, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(12, #[6,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [8450,273,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,273,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q55
def p56 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,6]),(9, #[3,0,0,0,0,0,5]),(13, #[0,0,0,4,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [8452,273,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8452,273,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
def p58 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,0,5]),(4, #[0,0,0,0,3,0,0]),(8, #[4,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0])]
theorem q58 : FanoMRV.check 4 (block ps) p58 18 0 [224,8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [224,8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q58
def p59 : FanoMRV.Plan := #[(15, #[2,0,0,0,5,0,9]),(10, #[0,0,0,0,0,3,4]),(13, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,6,0,0]),(9, #[0,0,7,0,0,0,8]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [1120,8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1120,8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
def p60 : FanoMRV.Plan := #[(15, #[2,0,0,0,7,0,0]),(10, #[0,0,0,3,0,5,0]),(14, #[0,0,0,0,0,4,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(7, #[9,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q60 : FanoMRV.check 4 (block ps) p60 18 0 [8288,8456,273,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep15
