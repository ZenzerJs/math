import F2435Rep7C14
namespace ShanDenseSearch.Fano2435.Rep7
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s7_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q75
theorem s7_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s7_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s7_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_75 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p79 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,13]),(2, #[3,5,10,0,0,0,0]),(3, #[4,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,6,7,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,0,0]),(6, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,11,12,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,14,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
def p80 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,13]),(2, #[3,5,8,0,0,0,0]),(3, #[4,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,6,7,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(3, #[0,9,12,0,0,0,0]),(4, #[10,0,0,0,0,0,0]),(6, #[0,0,11,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,14,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q80 : FanoMRV.check 4 (block ps) p80 18 0 [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_80 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q80
def p81 : FanoMRV.Plan := #[(2, #[0,2,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q81 : FanoMRV.check 4 (block ps) p81 18 0 [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q81
end ShanDenseSearch.Fano2435.Rep7
