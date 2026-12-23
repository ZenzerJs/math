import F2435Rep22C5
namespace ShanDenseSearch.Fano2435.Rep22
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [2592,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
theorem s22_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s22_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · exact s22_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p36 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(3, #[0,0,0,0,3,6,0]),(4, #[0,0,0,4,0,5,0]),(15, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,7,8,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,0,10,0,14,17,0]),(8, #[0,0,0,11,0,0,13]),(9, #[0,0,0,0,0,0,12]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[15,0,0,16,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,0,18,0,0,20]),(16, #[19,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,21,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p37 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,9,0]),(3, #[0,0,0,0,3,6,0]),(4, #[0,0,0,4,0,5,0]),(15, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,7,8,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,10,16,0]),(15, #[11,0,0,13,0,0,0]),(4, #[0,0,12,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,14,0,0]),(4, #[0,0,15,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[17,0,0,19,0,0,0]),(4, #[0,0,18,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,20,0]),(4, #[0,0,21,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
def p39 : FanoMRV.Plan := #[(3, #[0,2,0,0,6,9,0]),(12, #[0,0,0,3,0,0,5]),(13, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[7,0,0,8,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,0,10,0,0,12]),(16, #[11,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,13,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [580,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p40 : FanoMRV.Plan := #[(3, #[0,0,0,0,2,8,0]),(15, #[3,0,0,5,0,0,0]),(4, #[0,4,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,6,0,0]),(4, #[0,7,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[9,0,0,11,0,0,0]),(4, #[0,10,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,12,0]),(4, #[0,13,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
end ShanDenseSearch.Fano2435.Rep22
