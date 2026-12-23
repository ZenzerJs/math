import F2435Rep10C9
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p43 : FanoMRV.Plan := #[(12, #[2,0,8,0,0,0,0]),(14, #[0,0,3,0,0,6,0]),(15, #[0,0,0,4,0,0,0]),(9, #[5,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [6146,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6146,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
def p44 : FanoMRV.Plan := #[(8, #[2,0,8,0,0,0,0]),(10, #[0,0,3,0,0,6,0]),(15, #[0,0,0,4,0,0,0]),(13, #[5,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [6148,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6148,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
def p45 : FanoMRV.Plan := #[(15, #[2,0,6,0,0,0,0]),(8, #[0,0,3,4,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[7,0,0,9,0,0,0]),(12, #[0,0,0,8,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[10,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [6152,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6152,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
theorem s10_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [6145,6146,6148,6152,6160,6176,6208] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6145 = false := by decide +kernel
    simp [err] at ha
  · exact s10_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6160 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6160 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6176 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] 6208 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep10
