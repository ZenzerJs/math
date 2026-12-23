import F2435Rep11C38
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_166 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4114,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q166
def p167 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,2]),(3, #[0,0,0,3,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q167 : FanoMRV.check 4 (block ps) p167 18 0 [8210,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_167 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8210,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q167
theorem s11_163 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 8 [146,274,530,1042,2066,4114,8210] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 146 = false := by decide +kernel
    simp [err] at ha
  · exact s11_164 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 530 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 530 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 1042 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 1042 = false := by decide +kernel
    simp [err] at ha
  · exact s11_165 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_166 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_167 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p169 : FanoMRV.Plan := #[(12, #[2,0,0,0,5,0,0]),(3, #[0,3,0,4,0,0,0]),(14, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q169 : FanoMRV.check 4 (block ps) p169 18 0 [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_169 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q169
def p170 : FanoMRV.Plan := #[(8, #[2,0,0,0,5,0,0]),(3, #[0,0,3,4,0,0,0]),(10, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q170 : FanoMRV.check 4 (block ps) p170 18 0 [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_170 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q170
def p171 : FanoMRV.Plan := #[(15, #[2,0,0,0,7,0,0]),(3, #[0,3,4,5,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0]),(3, #[0,8,10,0,0,0,0]),(8, #[9,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[11,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q171 : FanoMRV.check 4 (block ps) p171 18 0 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_171 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q171
def p172 : FanoMRV.Plan := #[(3, #[0,0,0,0,0,2,0]),(8, #[3,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q172 : FanoMRV.check 4 (block ps) p172 18 0 [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_172 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q172
end ShanDenseSearch.Fano2435.Rep11
