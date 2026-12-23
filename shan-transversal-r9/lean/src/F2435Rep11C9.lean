import F2435Rep11C8
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p34 : FanoMRV.Plan := #[(3, #[2,0,0,0,0,21,0]),(15, #[0,0,0,0,3,13,0]),(6, #[4,0,0,0,7,0,0]),(5, #[0,0,0,0,0,5,0]),(7, #[0,0,0,0,0,6,0]),(11, #[0,0,0,0,0,0,0]),(5, #[8,0,0,0,0,10,0]),(10, #[9,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,11,12,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[14,0,0,0,18,0,0]),(5, #[0,0,0,0,15,0,0]),(4, #[0,16,17,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[19,0,0,0,0,0,0]),(10, #[20,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [4640,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
theorem s11_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s11_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p37 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(12, #[0,0,0,3,0,0,5]),(14, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,7,0,0,9]),(10, #[0,0,0,0,0,0,8]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(15, #[0,0,0,11,0,0,17]),(16, #[12,0,0,0,15,0,16]),(2, #[0,13,14,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
def p38 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(12, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(16, #[0,8,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q38 : FanoMRV.check 4 (block ps) p38 18 0 [2081,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q38
def p39 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,9]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(4, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(2, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [4129,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p40 : FanoMRV.Plan := #[(3, #[0,2,7,12,0,0,0]),(4, #[0,0,3,4,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,5]),(12, #[0,0,0,6,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,8,0,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,10]),(8, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,13,15,0,0,0,0]),(12, #[0,0,0,0,0,0,14]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,16]),(10, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [8225,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep11
