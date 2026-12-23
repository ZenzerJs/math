import F2435Rep8C8
namespace ShanDenseSearch.Fano2435.Rep8
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s8_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · exact s8_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s8_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p41 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(9, #[0,0,0,0,0,3,0]),(10, #[0,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [2308,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
def p43 : FanoMRV.Plan := #[(2, #[2,11,0,0,15,19,0]),(14, #[0,0,0,0,3,9,0]),(10, #[0,0,0,0,0,4,0]),(15, #[5,7,0,0,0,0,0]),(16, #[0,6,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[8,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,10,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,12,13,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,14,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,16,17,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,18,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,20,21,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,22,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
def p44 : FanoMRV.Plan := #[(2, #[2,11,0,0,13,15,0]),(14, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,4,0]),(12, #[5,7,0,0,0,0,9]),(4, #[0,0,0,0,6,0,0]),(6, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,10,0]),(7, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,12,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,14,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,16,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
def p45 : FanoMRV.Plan := #[(2, #[2,9,0,0,13,17,0]),(14, #[0,0,0,0,3,6,0]),(10, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,7,0,0,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,10,11,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,12,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,14,15,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,16,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,18,19,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,20,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
end ShanDenseSearch.Fano2435.Rep8
