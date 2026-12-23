import F2435Rep10C14
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s10_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p63 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p65 : FanoMRV.Plan := #[(8, #[0,2,0,0,8,9,17]),(13, #[3,0,0,0,0,0,0]),(4, #[4,0,0,7,0,0,0]),(15, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(4, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[13,0,0,0,0,0,0]),(2, #[0,0,0,14,0,0,0]),(14, #[0,0,15,0,0,0,0]),(4, #[16,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,18]),(3, #[19,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
def p68 : FanoMRV.Plan := #[(3, #[0,0,2,0,6,9,0]),(8, #[0,3,0,0,5,0,0]),(9, #[0,0,0,0,4,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,7,0,0,0,0,8]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,10,0,0,12,0,0]),(9, #[0,0,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [194,4609,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [194,4609,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
def p69 : FanoMRV.Plan := #[(3, #[0,0,2,0,7,12,0]),(8, #[3,5,0,0,0,0,0]),(9, #[0,4,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[6,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[8,10,0,0,0,0,0]),(12, #[9,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[11,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[13,15,0,0,0,0,0]),(13, #[14,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[16,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q69 : FanoMRV.check 4 (block ps) p69 18 0 [2114,4609,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,4609,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q69
end ShanDenseSearch.Fano2435.Rep10
