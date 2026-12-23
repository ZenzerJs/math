import F2435Rep9C34
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_154 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4114,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q154
def p155 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,2]),(3, #[0,0,0,3,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q155 : FanoMRV.check 4 (block ps) p155 18 0 [8210,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_155 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8210,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q155
theorem s9_151 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 8 [146,274,530,1042,2066,4114,8210] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 146 = false := by decide +kernel
    simp [err] at ha
  · exact s9_152 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 530 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 530 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 1042 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 1042 = false := by decide +kernel
    simp [err] at ha
  · exact s9_153 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_154 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_155 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p157 : FanoMRV.Plan := #[(12, #[2,0,0,0,5,0,0]),(4, #[0,3,0,4,0,0,0]),(14, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q157 : FanoMRV.check 4 (block ps) p157 18 0 [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_157 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q157
def p158 : FanoMRV.Plan := #[(8, #[2,0,0,0,5,0,0]),(4, #[0,0,3,4,0,0,0]),(10, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q158 : FanoMRV.check 4 (block ps) p158 18 0 [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_158 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q158
def p159 : FanoMRV.Plan := #[(15, #[2,0,0,0,13,0,0]),(3, #[0,3,8,0,0,12,0]),(4, #[0,4,0,5,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[6,0,0,0,0,0,0]),(13, #[0,0,0,0,0,7,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,9,10,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,11,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,14,16,0,0,0,0]),(3, #[0,15,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,17,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q159 : FanoMRV.check 4 (block ps) p159 18 0 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_159 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q159
def p160 : FanoMRV.Plan := #[(4, #[0,0,0,0,0,2,0]),(3, #[0,0,0,0,0,0,0])]
theorem q160 : FanoMRV.check 4 (block ps) p160 18 0 [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_160 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q160
end ShanDenseSearch.Fano2435.Rep9
