import F2435Rep9C5
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p27 : FanoMRV.Plan := #[(4, #[0,2,6,10,0,0,0]),(12, #[0,0,0,3,0,0,5]),(14, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,7,0,0,9]),(10, #[0,0,0,0,0,0,8]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(15, #[0,0,0,11,0,0,17]),(16, #[12,0,0,0,15,0,16]),(3, #[13,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,14]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q27 : FanoMRV.check 4 (block ps) p27 18 0 [289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
def p28 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,0,8,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,11,0,0,13,0]),(7, #[0,0,12,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(16, #[14,16,0,0,0,0,0]),(4, #[15,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,17,18,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [2081,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q28
def p29 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,0,8,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,11,0,0,13,0]),(4, #[12,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,14,16,0,0,0,0]),(4, #[0,15,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,17,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [4129,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
def p30 : FanoMRV.Plan := #[(4, #[0,2,6,10,0,0,0]),(12, #[0,0,0,3,0,0,5]),(14, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,7,0,0,9]),(10, #[0,0,0,0,0,0,8]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,11,0,0,17]),(3, #[12,0,0,0,0,0,0]),(16, #[13,15,0,0,16,0,0]),(8, #[0,0,0,0,0,0,14]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [8225,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
theorem s9_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 161 = false := by decide +kernel
    simp [err] at ha
  · exact s9_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s9_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep9
