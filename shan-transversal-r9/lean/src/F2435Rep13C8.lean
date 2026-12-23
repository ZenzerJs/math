import F2435Rep13C7
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(12, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(16, #[0,8,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [2081,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
def p36 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,10]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(3, #[0,0,0,8,0,0,0]),(4, #[9,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(2, #[0,0,0,12,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [4129,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p37 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(12, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(16, #[0,8,0,0,9,0,0]),(2, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [8225,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
theorem s13_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 161 = false := by decide +kernel
    simp [err] at ha
  · exact s13_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s13_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_37 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p39 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(8, #[4,0,0,0,0,0,0]),(10, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p40 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(14, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
end ShanDenseSearch.Fano2435.Rep13
