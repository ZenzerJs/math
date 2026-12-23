import F2435Rep9C16
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · exact s9_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s9_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p76 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(9, #[0,0,0,0,0,3,0]),(10, #[0,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q76 : FanoMRV.check 4 (block ps) p76 18 0 [2308,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q76
def p79 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,0,0]),(15, #[3,0,0,0,12,0,0]),(13, #[0,0,0,0,4,5,9]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,6,0]),(4, #[7,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,0,0,10,0,0,0]),(8, #[0,0,0,0,0,0,11]),(4, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,13,15]),(4, #[0,0,0,0,0,14,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,16,0]),(5, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [276,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [276,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
def p80 : FanoMRV.Plan := #[(9, #[0,0,0,0,0,0,0])]
theorem q80 : FanoMRV.check 4 (block ps) p80 18 0 [2068,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_80 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2068,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q80
def p81 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,8,0]),(4, #[3,0,6,0,0,0,0]),(3, #[4,0,0,0,0,5,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,7,0,0]),(14, #[0,0,0,0,0,0,0]),(3, #[9,0,0,0,0,0,0]),(4, #[10,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q81 : FanoMRV.check 4 (block ps) p81 18 0 [4116,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4116,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q81
def p82 : FanoMRV.Plan := #[(9, #[0,0,0,0,0,0,2]),(3, #[3,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [8212,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8212,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
end ShanDenseSearch.Fano2435.Rep9
