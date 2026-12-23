import F2435Rep0C0
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s0_3 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [194,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [194,2305,1537,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [194,2305,1537,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [194,2305,1537,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [194,2305,1537,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [194,2305,1537,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [194,2305,1537,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [194,2305,1537,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [194,2305,1537,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [194,2305,1537,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [194,2305,1537,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s0_4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [194,2305,1537,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [194,2305,1537,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p10 : FanoMRV.Plan := #[(6, #[0,0,0,0,0,2,20]),(2, #[0,0,0,3,10,17,0]),(3, #[0,0,4,0,7,0,0]),(4, #[0,0,0,0,5,0,0]),(13, #[0,0,0,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(15, #[0,0,0,0,9,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,11,14,0,0,0]),(4, #[0,0,0,12,0,0,0]),(13, #[0,0,0,0,13,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,15,0,0,0,0]),(15, #[0,0,0,16,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,18,0,19,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,21,0]),(8, #[0,0,0,0,0,0,0])]
theorem q10 : FanoMRV.check 4 (block ps) p10 18 0 [145,196,4162,2305,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_10 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,196,4162,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q10
def p11 : FanoMRV.Plan := #[(6, #[2,0,0,0,0,0,20]),(2, #[0,0,0,3,10,13,0]),(3, #[0,0,4,0,0,7,0]),(4, #[0,0,0,0,0,5,0]),(12, #[0,0,0,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(16, #[0,0,0,0,9,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,11,0,12,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,14,17,0,0,0]),(4, #[0,0,0,15,0,0,0]),(12, #[0,0,0,0,16,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,18,0,0,0,0]),(16, #[0,0,0,19,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,21,0]),(12, #[0,0,0,0,0,0,0])]
theorem q11 : FanoMRV.check 4 (block ps) p11 18 0 [4113,196,4162,2305,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_11 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,196,4162,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q11
def p12 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q12 : FanoMRV.check 4 (block ps) p12 18 0 [8209,196,4162,2305,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_12 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,196,4162,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q12
end ShanDenseSearch.Fano2435.Rep0
