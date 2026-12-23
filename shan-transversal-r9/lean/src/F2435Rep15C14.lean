import F2435Rep15C13
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s15_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p65 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
def p67 : FanoMRV.Plan := #[(8, #[0,2,0,0,8,9,15]),(13, #[3,0,0,0,0,0,0]),(3, #[4,0,0,7,0,0,0]),(15, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(3, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(2, #[13,0,0,0,0,0,0]),(3, #[0,0,0,14,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(2, #[17,0,0,0,0,0,0]),(15, #[0,18,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q67 : FanoMRV.check 4 (block ps) p67 18 0 [138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q67
def p68 : FanoMRV.Plan := #[(8, #[2,7,0,0,12,0,13]),(9, #[0,3,0,0,4,0,5]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(13, #[8,0,0,0,0,0,0]),(9, #[0,0,0,0,9,0,10]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,11]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,14]),(15, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
def p69 : FanoMRV.Plan := #[(3, #[2,0,3,0,4,5,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q69 : FanoMRV.check 4 (block ps) p69 18 0 [8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q69
end ShanDenseSearch.Fano2435.Rep15
