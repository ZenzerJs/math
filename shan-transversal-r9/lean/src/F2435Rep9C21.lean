import F2435Rep9C20
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · exact s9_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · exact s9_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p96 : FanoMRV.Plan := #[(5, #[2,0,0,13,0,0,0]),(16, #[0,0,0,3,0,0,12]),(6, #[0,0,0,0,0,0,4]),(15, #[0,0,5,0,0,7,0]),(7, #[0,0,0,0,0,0,6]),(11, #[0,0,0,0,0,0,0]),(3, #[0,8,10,0,0,0,0]),(10, #[9,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,11,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[0,0,0,14,0,0,17]),(6, #[15,0,0,0,0,0,16]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q96 : FanoMRV.check 4 (block ps) p96 18 0 [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q96
def p97 : FanoMRV.Plan := #[(6, #[2,0,0,13,0,0,0]),(15, #[0,0,0,3,0,0,12]),(5, #[0,0,0,0,0,0,4]),(16, #[0,0,5,0,0,7,0]),(7, #[0,0,0,0,0,0,6]),(11, #[0,0,0,0,0,0,0]),(3, #[0,8,10,0,0,0,0]),(10, #[9,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,11,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,14,0,0,17]),(5, #[15,0,0,0,0,0,16]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q97 : FanoMRV.check 4 (block ps) p97 18 0 [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q97
end ShanDenseSearch.Fano2435.Rep9
