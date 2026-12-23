import F2435Rep20C19
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p86 : FanoMRV.Plan := #[(3, #[0,2,0,12,18,0,0]),(2, #[0,3,0,6,11,0,0]),(8, #[4,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,9,0]),(4, #[0,0,0,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,10,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,13,16,0]),(6, #[0,14,0,0,0,0,15]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,17]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,19,0,20,0]),(15, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q86 : FanoMRV.check 4 (block ps) p86 18 0 [580,2114,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,2114,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q86
def p87 : FanoMRV.Plan := #[(3, #[0,0,0,2,6,0,0]),(9, #[0,0,0,0,0,3,4]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,5]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0])]
theorem q87 : FanoMRV.check 4 (block ps) p87 18 0 [4164,2114,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,2114,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q87
theorem s20_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s20_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s20_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p88 : FanoMRV.Plan := #[(14, #[0,0,2,0,16,0,0]),(2, #[0,0,0,3,12,0,0]),(15, #[4,0,0,8,0,0,0]),(16, #[0,0,0,0,5,0,0]),(4, #[0,0,0,0,6,0,0]),(3, #[0,7,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,9,0,0]),(16, #[0,0,0,0,10,0,0]),(3, #[0,11,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[13,0,0,0,15,0,0]),(16, #[0,0,0,0,14,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,17,21,0,0]),(13, #[0,0,0,0,0,18,19]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,20]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,22]),(8, #[0,0,0,0,0,0,0])]
theorem q88 : FanoMRV.check 4 (block ps) p88 18 0 [4162,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q88
end ShanDenseSearch.Fano2435.Rep20
