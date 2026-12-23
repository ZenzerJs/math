import F2435Rep12C32
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_140 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q140
def p141 : FanoMRV.Plan := #[(15, #[2,0,0,0,10,0,0]),(4, #[3,0,0,8,0,0,0]),(3, #[0,4,6,0,0,0,0]),(10, #[0,5,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(9, #[9,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[11,15,0,0,0,0,17]),(12, #[0,12,0,0,0,0,13]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(14, #[0,0,0,0,0,0,0]),(13, #[16,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,18]),(10, #[0,0,0,0,0,0,0])]
theorem q141 : FanoMRV.check 4 (block ps) p141 18 0 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_141 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q141
def p142 : FanoMRV.Plan := #[(8, #[2,0,0,0,4,0,0]),(12, #[0,0,0,0,3,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q142 : FanoMRV.check 4 (block ps) p142 18 0 [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_142 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q142
theorem s12_138 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s12_139 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_140 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_141 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s12_142 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p143 : FanoMRV.Plan := #[(3, #[0,2,3,4,0,5,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q143 : FanoMRV.check 4 (block ps) p143 18 0 [8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_143 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q143
end ShanDenseSearch.Fano2435.Rep12
