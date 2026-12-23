import F2435Rep9C23
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_103 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · exact s9_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s9_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_107 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p109 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(3, #[0,0,0,0,3,6,0]),(5, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(6, #[7,0,0,0,0,0,0]),(5, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,10,0,0,0]),(3, #[0,0,0,0,11,12,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q109 : FanoMRV.check 4 (block ps) p109 18 0 [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q109
def p111 : FanoMRV.Plan := #[(8, #[2,0,0,4,0,0,0]),(9, #[0,0,0,3,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [8452,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8452,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
def p112 : FanoMRV.Plan := #[(11, #[2,0,0,0,14,0,0]),(3, #[3,0,0,0,12,13,0]),(10, #[4,0,6,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,7,0,0,9,0,0]),(8, #[0,0,0,8,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[10,0,0,11,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[15,0,0,0,21,22,0]),(10, #[16,0,19,0,0,0,0]),(14, #[0,17,0,0,0,0,0]),(12, #[18,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(5, #[0,0,20,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q112 : FanoMRV.check 4 (block ps) p112 18 0 [8456,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q112
end ShanDenseSearch.Fano2435.Rep9
