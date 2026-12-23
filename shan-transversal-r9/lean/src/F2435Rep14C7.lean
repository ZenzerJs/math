import F2435Rep14C6
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
theorem s14_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s14_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p32 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,9,15]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,6,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[7,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(4, #[11,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,13,0,0,0]),(3, #[0,0,0,14,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(2, #[0,0,0,0,0,0,0])]
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
def p33 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(12, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(16, #[0,8,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [2081,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
def p34 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,9]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(4, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(2, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [4129,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(12, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(16, #[0,8,0,0,9,0,0]),(2, #[0,0,0,0,0,0,0]),(3, #[0,10,12,0,0,0,0]),(13, #[0,11,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,13,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [8225,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
end ShanDenseSearch.Fano2435.Rep14
