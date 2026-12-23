import F2435Rep11C18
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · exact s11_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s11_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p82 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(9, #[0,0,0,0,0,3,0]),(10, #[0,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [2308,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
def p85 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,0,0]),(15, #[3,0,0,0,11,0,0]),(4, #[4,8,0,0,0,0,0]),(10, #[0,0,0,0,0,0,5]),(14, #[0,0,0,0,6,0,0]),(2, #[0,0,0,0,7,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,9,0,10]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,12,14]),(3, #[0,0,0,0,0,13,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,15,0]),(5, #[0,0,0,0,0,0,0])]
theorem q85 : FanoMRV.check 4 (block ps) p85 18 0 [276,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [276,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q85
def p86 : FanoMRV.Plan := #[(9, #[0,0,0,0,0,0,0])]
theorem q86 : FanoMRV.check 4 (block ps) p86 18 0 [2068,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2068,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q86
def p87 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,6,0]),(4, #[3,0,0,0,0,0,0]),(3, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,5]),(6, #[0,0,0,0,0,0,0]),(3, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q87 : FanoMRV.check 4 (block ps) p87 18 0 [4116,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4116,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q87
def p88 : FanoMRV.Plan := #[(9, #[0,0,0,0,0,0,2]),(3, #[3,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q88 : FanoMRV.check 4 (block ps) p88 18 0 [8212,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8212,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q88
end ShanDenseSearch.Fano2435.Rep11
