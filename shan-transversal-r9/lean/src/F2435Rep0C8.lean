import F2435Rep0C7
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s0_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p40 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [2576,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
def p41 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [2592,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
theorem s0_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s0_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 2562 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 2562 = false := by decide +kernel
    simp [err] at ha
  · exact s0_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s0_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p42 : FanoMRV.Plan := #[(2, #[2,0,7,0,9,11,0]),(10, #[0,0,0,0,3,0,0]),(14, #[0,0,0,0,0,4,0]),(3, #[0,0,0,0,5,6,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,10,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,12,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
def p43 : FanoMRV.Plan := #[(2, #[2,0,9,0,13,17,0]),(10, #[0,0,0,0,3,6,0]),(14, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(14, #[0,0,7,0,0,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,10,11,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,12,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,14,15,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,16,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,18,19,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,20,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
end ShanDenseSearch.Fano2435.Rep0
