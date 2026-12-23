import F2435Rep14C16
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q81
def p82 : FanoMRV.Plan := #[(12, #[2,0,0,0,4,0,0]),(13, #[0,0,0,0,3,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
def p83 : FanoMRV.Plan := #[(13, #[2,0,0,0,5,0,0]),(16, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q83 : FanoMRV.check 4 (block ps) p83 18 0 [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q83
def p84 : FanoMRV.Plan := #[(12, #[2,0,0,0,5,0,0]),(15, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q84 : FanoMRV.check 4 (block ps) p84 18 0 [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q84
theorem s14_80 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_81 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_82 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s14_83 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_84 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p86 : FanoMRV.Plan := #[(14, #[2,7,0,0,0,0,0]),(4, #[0,0,0,0,3,5,0]),(9, #[0,0,0,0,0,0,4]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,10,12,0]),(12, #[0,0,0,0,9,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,11,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,13,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q86 : FanoMRV.check 4 (block ps) p86 18 0 [9217,8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9217,8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q86
def p87 : FanoMRV.Plan := #[(12, #[2,4,0,0,0,0,0]),(13, #[0,3,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q87 : FanoMRV.check 4 (block ps) p87 18 0 [9218,8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9218,8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q87
def p88 : FanoMRV.Plan := #[(13, #[2,5,0,0,0,0,0]),(16, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,6]),(8, #[0,0,0,0,0,0,0])]
theorem q88 : FanoMRV.check 4 (block ps) p88 18 0 [9232,8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep14
