import F2435Rep20C5
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
def p30 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [2592,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
theorem s20_16 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s20_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2562 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2562 = false := by decide +kernel
    simp [err] at ha
  · exact s20_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p33 : FanoMRV.Plan := #[(14, #[0,0,0,0,0,2,0]),(2, #[0,0,0,3,12,16,0]),(4, #[0,0,0,4,6,9,0]),(15, #[0,0,0,0,5,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,8]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,10,0,0]),(8, #[0,0,0,0,0,0,11]),(3, #[0,0,0,0,0,0,0]),(13, #[13,0,0,0,15,0,0]),(4, #[0,0,0,0,0,14,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[17,0,0,0,19,0,0]),(4, #[0,0,0,0,18,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [578,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
def p36 : FanoMRV.Plan := #[(3, #[0,0,0,2,10,12,0]),(11, #[3,6,0,0,0,0,0]),(12, #[0,0,0,0,0,4,5]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,7,8]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,9,0]),(8, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [4616,2116,4162,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,2116,4162,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p37 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,5,0]),(3, #[0,0,0,0,0,3,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[6,0,0,0,0,0,0]),(3, #[0,0,0,0,0,7,0]),(11, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [4624,2116,4162,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2116,4162,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
def p38 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,5,0]),(3, #[0,0,0,0,3,0,0]),(8, #[0,0,4,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[6,0,0,0,0,0,0]),(3, #[0,0,0,0,7,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q38 : FanoMRV.check 4 (block ps) p38 18 0 [4640,2116,4162,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2116,4162,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q38
end ShanDenseSearch.Fano2435.Rep20
