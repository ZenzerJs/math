import F2435Rep13C30
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_136 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q136
def p137 : FanoMRV.Plan := #[(15, #[2,0,0,0,8,0,0]),(8, #[0,3,0,0,6,0,7]),(13, #[4,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[9,13,0,0,0,0,15]),(12, #[0,10,0,0,0,0,11]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,12]),(14, #[0,0,0,0,0,0,0]),(13, #[14,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(10, #[0,0,0,0,0,0,0])]
theorem q137 : FanoMRV.check 4 (block ps) p137 18 0 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_137 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q137
def p138 : FanoMRV.Plan := #[(8, #[2,0,0,0,4,0,0]),(12, #[0,0,0,0,3,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q138 : FanoMRV.check 4 (block ps) p138 18 0 [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_138 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q138
theorem s13_134 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s13_135 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_136 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_137 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s13_138 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p139 : FanoMRV.Plan := #[(3, #[0,2,3,4,0,5,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q139 : FanoMRV.check 4 (block ps) p139 18 0 [8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_139 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q139
end ShanDenseSearch.Fano2435.Rep13
