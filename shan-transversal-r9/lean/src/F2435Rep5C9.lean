import F2435Rep5C8
namespace ShanDenseSearch.Fano2435.Rep5
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s5_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
def p42 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [2576,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
def p43 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,4,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [2592,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
theorem s5_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s5_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s5_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p44 : FanoMRV.Plan := #[(2, #[2,13,0,0,15,17,0]),(14, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,4,0]),(12, #[5,9,0,0,0,0,11]),(13, #[0,6,0,0,0,0,7]),(4, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,8,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,14,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,16,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,18,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
def p45 : FanoMRV.Plan := #[(2, #[2,9,0,0,13,17,0]),(14, #[0,0,0,0,3,6,0]),(10, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,7,0,0,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,10,11,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,12,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,14,15,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,16,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,18,19,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,20,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
end ShanDenseSearch.Fano2435.Rep5
