import F2435Rep14C32
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_150 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s14_151 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_152 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_153 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s14_154 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p156 : FanoMRV.Plan := #[(12, #[2,5,0,0,0,0,0]),(14, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0])]
theorem q156 : FanoMRV.check 4 (block ps) p156 18 0 [9218,8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_156 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9218,8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q156
def p157 : FanoMRV.Plan := #[(8, #[2,5,0,0,0,0,0]),(10, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0])]
theorem q157 : FanoMRV.check 4 (block ps) p157 18 0 [9220,8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_157 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9220,8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q157
def p158 : FanoMRV.Plan := #[(15, #[2,7,0,0,0,0,0]),(4, #[0,3,5,0,0,0,0]),(13, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,6]),(12, #[0,0,0,0,0,0,0]),(4, #[0,8,10,0,0,12,0]),(12, #[0,0,0,0,9,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,11,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,13,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q158 : FanoMRV.check 4 (block ps) p158 18 0 [9224,8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_158 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9224,8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q158
def p159 : FanoMRV.Plan := #[(8, #[2,4,0,0,0,0,0]),(12, #[0,3,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q159 : FanoMRV.check 4 (block ps) p159 18 0 [9248,8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_159 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9248,8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q159
end ShanDenseSearch.Fano2435.Rep14
