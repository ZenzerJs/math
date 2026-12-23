import F2435Rep12C4
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [196,4612,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [196,4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
def p23 : FanoMRV.Plan := #[(10, #[2,0,6,0,0,14,0]),(12, #[0,3,0,0,4,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,5,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,7,0,0,10,0,13]),(9, #[8,0,0,0,0,0,0]),(3, #[0,0,0,9,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,11,0,0]),(6, #[0,0,0,0,0,12,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,15,0,0,16,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [140,1092,4612,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,1092,4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
def p24 : FanoMRV.Plan := #[(10, #[2,0,6,0,0,8,0]),(4, #[0,3,0,0,0,0,0]),(3, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,7]),(6, #[0,0,0,0,0,0,0]),(12, #[0,9,0,0,10,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [8204,1092,4612,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,1092,4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
theorem s12_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1092,4612,2312,1537,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s12_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p25 : FanoMRV.Plan := #[(11, #[2,0,0,11,0,0,0]),(8, #[0,0,3,4,7,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,5,0,0,0]),(6, #[0,6,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,8,0,0]),(12, #[0,0,0,9,0,0,0]),(16, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(8, #[0,0,12,13,17,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,14,0]),(13, #[15,0,0,0,0,0,0]),(6, #[0,16,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,18,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [8260,4612,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8260,4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
end ShanDenseSearch.Fano2435.Rep12
