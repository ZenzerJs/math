import F2435Rep16C5
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p28 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(12, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(16, #[0,8,0,0,0,0,0]),(7, #[0,9,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [2081,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q28
def p29 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,10]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(3, #[0,0,0,8,0,0,0]),(4, #[9,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(3, #[0,0,0,12,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [4129,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
def p30 : FanoMRV.Plan := #[(2, #[0,2,7,12,0,0,0]),(4, #[0,0,3,4,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,5]),(12, #[0,0,0,6,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,8,0,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,10]),(8, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,13,15,0,0,0,0]),(12, #[0,0,0,0,0,0,14]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,16]),(10, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [8225,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
theorem s16_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 161 = false := by decide +kernel
    simp [err] at ha
  · exact s16_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s16_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p32 : FanoMRV.Plan := #[(8, #[2,0,7,8,0,0,9]),(13, #[0,3,0,0,0,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,5,0,0,0]),(4, #[6,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(10, #[0,0,0,0,0,0,0])]
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [161,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
def p34 : FanoMRV.Plan := #[(14, #[0,0,0,2,0,0,4]),(4, #[0,0,3,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [8450,289,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,4]),(4, #[0,3,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep16
