import F2435Rep14C31
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p149 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,2]),(4, #[0,0,0,3,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q149 : FanoMRV.check 4 (block ps) p149 18 0 [8210,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_149 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8210,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q149
theorem s14_145 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 8 [146,274,530,1042,2066,4114,8210] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 146 = false := by decide +kernel
    simp [err] at ha
  · exact s14_146 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 530 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 530 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 1042 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 1042 = false := by decide +kernel
    simp [err] at ha
  · exact s14_147 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_148 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_149 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p151 : FanoMRV.Plan := #[(12, #[2,0,0,0,5,0,0]),(14, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q151 : FanoMRV.check 4 (block ps) p151 18 0 [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_151 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q151
def p152 : FanoMRV.Plan := #[(8, #[2,0,0,0,5,0,0]),(10, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q152 : FanoMRV.check 4 (block ps) p152 18 0 [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_152 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q152
def p153 : FanoMRV.Plan := #[(15, #[2,0,0,0,12,0,0]),(3, #[3,0,0,10,0,0,0]),(6, #[4,0,8,0,0,0,0]),(10, #[0,5,0,0,0,0,7]),(14, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,9,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[11,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[13,17,0,0,0,0,20]),(12, #[0,14,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,16]),(14, #[0,0,0,0,0,0,0]),(13, #[18,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,19]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,21]),(10, #[0,0,0,0,0,0,0])]
theorem q153 : FanoMRV.check 4 (block ps) p153 18 0 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_153 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q153
def p154 : FanoMRV.Plan := #[(8, #[2,0,0,0,4,0,0]),(12, #[0,0,0,0,3,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q154 : FanoMRV.check 4 (block ps) p154 18 0 [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_154 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q154
end ShanDenseSearch.Fano2435.Rep14
