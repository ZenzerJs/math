import F2435Rep12C34
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q149 : FanoMRV.check 4 (block ps) p149 18 0 [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_149 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q149
def p150 : FanoMRV.Plan := #[(9, #[2,0,0,0,5,0,0]),(10, #[0,0,0,0,3,4,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q150 : FanoMRV.check 4 (block ps) p150 18 0 [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_150 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q150
def p151 : FanoMRV.Plan := #[(16, #[2,0,0,0,10,0,0]),(4, #[3,0,0,8,0,0,0]),(3, #[0,4,6,0,0,0,0]),(10, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0]),(8, #[9,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[11,15,0,0,0,0,17]),(13, #[0,12,0,0,0,0,13]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,14]),(14, #[0,0,0,0,0,0,0]),(12, #[16,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,18]),(10, #[0,0,0,0,0,0,0])]
theorem q151 : FanoMRV.check 4 (block ps) p151 18 0 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_151 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q151
def p152 : FanoMRV.Plan := #[(9, #[2,0,0,0,4,0,0]),(13, #[0,0,0,0,3,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q152 : FanoMRV.check 4 (block ps) p152 18 0 [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_152 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q152
theorem s12_148 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s12_149 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_150 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_151 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_152 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p153 : FanoMRV.Plan := #[(3, #[0,2,3,4,5,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q153 : FanoMRV.check 4 (block ps) p153 18 0 [8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_153 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q153
end ShanDenseSearch.Fano2435.Rep12
