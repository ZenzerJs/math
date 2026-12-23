import F2435Rep10C8
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p36 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,0,8,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(15, #[0,0,11,0,0,16,0]),(2, #[0,12,14,0,0,0,0]),(13, #[0,0,0,0,13,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,15,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,17,19,0,0,0,0]),(13, #[0,0,0,0,18,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,20,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [4129,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p37 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,8,13]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(3, #[5,7,0,0,0,0,0]),(4, #[0,0,6,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[9,0,0,0,0,11,0]),(4, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,12,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [8225,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
theorem s10_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 161 = false := by decide +kernel
    simp [err] at ha
  · exact s10_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s10_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_37 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p39 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,4,0,0,0]),(8, #[5,0,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p40 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,4,0,0,0]),(12, #[5,0,0,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
def p41 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(3, #[0,3,6,0,0,0,0]),(7, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(11, #[7,0,0,0,0,0,0]),(7, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,10,12,0,0,0,0]),(14, #[0,0,11,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(10, #[0,0,13,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
end ShanDenseSearch.Fano2435.Rep10
