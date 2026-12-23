import F2435Rep15C19
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · exact s15_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s15_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p96 : FanoMRV.Plan := #[(8, #[2,0,7,8,0,0,9]),(13, #[0,3,0,0,0,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,6]),(5, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(15, #[0,0,0,0,0,0,0])]
theorem q96 : FanoMRV.check 4 (block ps) p96 18 0 [140,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q96
def p99 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,0,5]),(4, #[0,0,3,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0])]
theorem q99 : FanoMRV.check 4 (block ps) p99 18 0 [194,8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [194,8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q99
def p100 : FanoMRV.Plan := #[(14, #[2,0,0,0,5,0,9]),(15, #[0,0,0,0,0,3,4]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,6,0,0,0,0]),(8, #[0,0,7,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0])]
theorem q100 : FanoMRV.check 4 (block ps) p100 18 0 [1090,8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_100 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1090,8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q100
def p101 : FanoMRV.Plan := #[(14, #[2,0,0,0,7,0,0]),(15, #[0,0,0,3,0,5,0]),(16, #[0,0,0,0,0,4,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(5, #[9,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q101 : FanoMRV.check 4 (block ps) p101 18 0 [8258,8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_101 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8258,8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q101
end ShanDenseSearch.Fano2435.Rep15
