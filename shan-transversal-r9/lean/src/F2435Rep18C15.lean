import F2435Rep18C14
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p64 : FanoMRV.Plan := #[(2, #[0,2,0,0,11,17,0]),(4, #[0,0,0,3,5,8,0]),(15, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,7,0,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,9]),(12, #[0,0,0,0,10,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,12,13,14,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,15]),(3, #[0,0,16,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,18,19,22,0]),(15, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,20]),(3, #[0,0,21,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [580,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p66 : FanoMRV.Plan := #[(3, #[0,0,0,2,9,16,0]),(15, #[3,0,6,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(4, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,10,0,0,0,0]),(9, #[11,13,0,0,0,0,0]),(4, #[0,0,0,0,0,12,0]),(13, #[0,0,0,0,0,0,0]),(5, #[0,0,0,14,0,0,0]),(12, #[15,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,17,0,0,0,0]),(8, #[18,20,0,0,0,0,0]),(4, #[0,0,0,0,19,0,0]),(12, #[0,0,0,0,0,0,0]),(6, #[0,0,0,21,0,0,0]),(13, #[22,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4610,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
def p67 : FanoMRV.Plan := #[(3, #[0,0,0,2,0,6,0]),(15, #[3,0,0,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(4, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q67 : FanoMRV.check 4 (block ps) p67 18 0 [4624,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q67
def p68 : FanoMRV.Plan := #[(3, #[0,0,0,2,6,0,0]),(16, #[3,0,0,0,0,0,0]),(15, #[0,0,4,0,0,0,0]),(4, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [4640,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
theorem s18_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s18_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s18_67 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep18
