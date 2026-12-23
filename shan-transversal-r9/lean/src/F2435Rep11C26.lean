import F2435Rep11C25
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q110 : FanoMRV.check 4 (block ps) p110 18 0 [1041,8464,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1041,8464,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q110
theorem s11_108 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · exact s11_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 8209 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] 8209 = false := by decide +kernel
    simp [err] at ha
def p112 : FanoMRV.Plan := #[(15, #[0,0,0,2,0,0,9]),(5, #[0,0,0,0,0,0,3]),(16, #[0,0,4,0,0,6,0]),(7, #[0,0,0,0,0,0,5]),(11, #[0,0,0,0,0,0,0]),(4, #[0,7,8,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[0,0,0,10,0,0,0]),(10, #[11,0,0,0,14,15,0]),(14, #[0,0,0,0,12,13,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q112 : FanoMRV.check 4 (block ps) p112 18 0 [161,8480,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,8480,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q112
def p113 : FanoMRV.Plan := #[(15, #[0,0,0,2,0,0,10]),(5, #[3,0,0,0,0,0,5]),(10, #[4,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,6,8,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,9,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[11,0,0,0,0,0,0]),(10, #[12,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [1057,8480,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1057,8480,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
end ShanDenseSearch.Fano2435.Rep11
