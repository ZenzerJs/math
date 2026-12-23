import F2435Rep11C23
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s11_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p106 : FanoMRV.Plan := #[(15, #[2,0,0,8,0,0,0]),(16, #[0,0,0,3,0,0,5]),(7, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,6,7,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,9]),(4, #[0,10,11,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q106 : FanoMRV.check 4 (block ps) p106 18 0 [161,8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_106 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q106
def p107 : FanoMRV.Plan := #[(15, #[2,0,0,6,0,0,0]),(16, #[0,0,0,0,0,0,3]),(10, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,0,10]),(4, #[0,8,9,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,11,12,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q107 : FanoMRV.check 4 (block ps) p107 18 0 [1057,8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_107 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1057,8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q107
end ShanDenseSearch.Fano2435.Rep11
