import F2435Rep14C15
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [2308,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
def p76 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,0,0]),(15, #[3,0,0,0,11,0,0]),(4, #[4,8,0,0,0,0,0]),(10, #[0,0,0,0,0,0,5]),(14, #[0,0,0,0,6,0,0]),(2, #[0,0,0,0,7,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,9,0,10]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,12,13]),(3, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,14,0]),(5, #[0,0,0,0,0,0,0])]
theorem q76 : FanoMRV.check 4 (block ps) p76 18 0 [276,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [276,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q76
def p77 : FanoMRV.Plan := #[(9, #[0,0,0,0,0,0,0])]
theorem q77 : FanoMRV.check 4 (block ps) p77 18 0 [2068,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2068,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q77
def p78 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,5,0]),(4, #[3,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(6, #[0,0,0,0,0,0,0]),(4, #[6,0,0,0,0,0,0]),(3, #[0,0,0,7,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q78 : FanoMRV.check 4 (block ps) p78 18 0 [4116,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4116,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
def p79 : FanoMRV.Plan := #[(9, #[0,0,0,0,0,0,2]),(4, #[3,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [8212,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8212,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
theorem s14_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 12 [148,276,532,1044,2068,4116,8212] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 148 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 148 = false := by decide +kernel
    simp [err] at ha
  · exact s14_76 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 532 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 532 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 1044 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 1044 = false := by decide +kernel
    simp [err] at ha
  · exact s14_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_79 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p81 : FanoMRV.Plan := #[(14, #[2,0,0,0,12,0,0]),(3, #[3,0,0,5,0,0,0]),(8, #[4,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(7, #[6,0,10,0,0,0,0]),(15, #[0,7,0,0,0,0,9]),(16, #[0,0,0,0,0,0,8]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,11,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[13,17,0,0,0,0,20]),(13, #[0,14,0,0,0,0,15]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,16]),(16, #[0,0,0,0,0,0,0]),(9, #[18,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,19]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,21]),(15, #[0,0,0,0,0,0,0])]
theorem q81 : FanoMRV.check 4 (block ps) p81 18 0 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep14
