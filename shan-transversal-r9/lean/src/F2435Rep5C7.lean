import F2435Rep5C6
namespace ShanDenseSearch.Fano2435.Rep5
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [2576,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
def p33 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [2592,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
theorem s5_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s5_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 2562 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 2562 = false := by decide +kernel
    simp [err] at ha
  · exact s5_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s5_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p34 : FanoMRV.Plan := #[(2, #[2,0,13,0,15,17,0]),(10, #[0,0,0,0,3,0,0]),(14, #[0,0,0,0,0,4,0]),(8, #[5,9,0,0,0,0,11]),(9, #[0,6,0,0,0,0,7]),(4, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,8,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,0,0]),(13, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,12,0]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,14,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,16,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,18,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(2, #[2,0,9,0,13,17,0]),(10, #[0,0,0,0,3,6,0]),(14, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(14, #[0,0,7,0,0,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,10,11,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,12,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,14,15,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,16,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,18,19,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,20,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
end ShanDenseSearch.Fano2435.Rep5
