import F2435Rep11C9
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
theorem s11_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 161 = false := by decide +kernel
    simp [err] at ha
  · exact s11_37 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s11_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p42 : FanoMRV.Plan := #[(3, #[0,2,0,3,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,5,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
def p43 : FanoMRV.Plan := #[(3, #[0,0,2,3,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,5,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
def p44 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,11,0]),(7, #[3,0,0,0,7,0,0]),(11, #[0,0,0,0,4,0,0]),(13, #[5,0,0,0,0,0,0]),(9, #[0,0,0,0,0,6,0]),(12, #[0,0,0,0,0,0,0]),(11, #[8,0,0,0,0,0,0]),(13, #[0,0,0,0,0,9,0]),(9, #[10,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[12,0,0,0,0,0,0]),(6, #[13,0,0,0,15,0,0]),(10, #[14,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,16,18,0,0,0,0]),(11, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,19,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
def p45 : FanoMRV.Plan := #[(3, #[2,0,0,0,0,16,0]),(6, #[3,0,0,0,9,0,0]),(8, #[4,0,7,8,0,0,0]),(13, #[0,5,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[10,0,13,14,0,0,0]),(14, #[11,0,0,0,0,0,0]),(9, #[0,12,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,15,0,0,0]),(11, #[0,0,0,0,0,0,0]),(8, #[17,0,0,19,0,0,0]),(12, #[0,0,0,18,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
end ShanDenseSearch.Fano2435.Rep11
