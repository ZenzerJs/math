import F2435Rep14C13
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2312,1538,7,56,73,896,3200,12416,5376] 4610 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2312,1538,7,56,73,896,3200,12416,5376] 4610 = false := by decide +kernel
    simp [err] at ha
  · exact s14_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2312,1538,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2312,1538,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s14_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2312,1538,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2312,1538,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p68 : FanoMRV.Plan := #[(10, #[2,7,0,0,0,0,0]),(4, #[0,0,0,0,3,5,0]),(13, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,10,12,0]),(8, #[0,0,0,0,9,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,11,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,13,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [9217,8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9217,8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
def p69 : FanoMRV.Plan := #[(8, #[2,4,0,0,0,0,0]),(9, #[0,3,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q69 : FanoMRV.check 4 (block ps) p69 18 0 [9220,8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9220,8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q69
def p70 : FanoMRV.Plan := #[(9, #[2,5,0,0,0,0,0]),(16, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,6]),(12, #[0,0,0,0,0,0,0])]
theorem q70 : FanoMRV.check 4 (block ps) p70 18 0 [9232,8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9232,8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q70
def p71 : FanoMRV.Plan := #[(8, #[2,5,0,0,0,0,0]),(15, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [9248,8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9248,8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
end ShanDenseSearch.Fano2435.Rep14
