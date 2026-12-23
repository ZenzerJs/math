import F2435Rep4C13
namespace ShanDenseSearch.Fano2435.Rep4
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p67 : FanoMRV.Plan := #[(2, #[2,9,0,0,13,17,0]),(14, #[0,0,3,0,0,6,0]),(10, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,7,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,10,0,0,11,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,14,0,0,15,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,16,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,18,0,0,19,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,20,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q67 : FanoMRV.check 4 (block ps) p67 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q67
theorem s4_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · exact s4_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s4_67 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p71 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,15]),(2, #[3,7,12,0,0,0,0]),(4, #[0,4,5,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,6,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[8,0,10,0,0,0,0]),(12, #[0,0,0,0,9,0,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,11,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[13,14,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,16,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
def p72 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,15]),(2, #[3,7,10,0,0,0,0]),(4, #[0,4,6,0,0,0,0]),(8, #[0,0,5,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[8,0,9,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[11,13,0,0,0,0,0]),(8, #[0,0,0,0,12,0,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,14,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,0,16,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
def p73 : FanoMRV.Plan := #[(2, #[0,2,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
end ShanDenseSearch.Fano2435.Rep4
