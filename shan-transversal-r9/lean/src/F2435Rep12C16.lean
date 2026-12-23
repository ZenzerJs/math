import F2435Rep12C15
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · exact s12_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s12_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p69 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(9, #[0,0,0,0,0,3,0]),(10, #[0,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q69 : FanoMRV.check 4 (block ps) p69 18 0 [2308,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q69
def p71 : FanoMRV.Plan := #[(12, #[0,2,0,0,8,9,15]),(9, #[3,0,0,0,0,0,0]),(3, #[4,0,0,7,0,0,0]),(15, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,12,0]),(3, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[13,0,0,14,0,0,0]),(15, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,16]),(15, #[0,17,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
def p73 : FanoMRV.Plan := #[(14, #[2,0,0,0,10,0,0]),(4, #[3,0,0,5,0,0,0]),(8, #[4,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,6,8,0]),(15, #[0,7,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,9]),(12, #[0,0,0,0,0,0,0]),(12, #[11,15,0,0,0,0,17]),(13, #[0,12,0,0,0,0,13]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,14]),(16, #[0,0,0,0,0,0,0]),(9, #[16,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,18]),(15, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
def p74 : FanoMRV.Plan := #[(12, #[2,0,0,0,4,0,0]),(13, #[0,0,0,0,3,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q74 : FanoMRV.check 4 (block ps) p74 18 0 [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q74
def p75 : FanoMRV.Plan := #[(13, #[2,0,0,0,5,0,0]),(16, #[0,0,0,0,3,4,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q75 : FanoMRV.check 4 (block ps) p75 18 0 [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep12
