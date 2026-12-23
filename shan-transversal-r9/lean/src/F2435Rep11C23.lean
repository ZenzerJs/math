import F2435Rep11C22
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 161 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · exact s11_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s11_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p103 : FanoMRV.Plan := #[(15, #[2,0,0,0,0,0,9]),(16, #[0,0,0,3,0,0,7]),(10, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(7, #[8,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(16, #[0,0,0,10,0,0,0]),(7, #[11,0,0,0,0,12,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q103 : FanoMRV.check 4 (block ps) p103 18 0 [161,1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_103 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q103
def p104 : FanoMRV.Plan := #[(15, #[2,0,0,0,0,0,7]),(16, #[0,0,0,3,0,0,0]),(10, #[0,0,0,0,4,5,0]),(11, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,6,0,0]),(7, #[0,0,0,0,0,0,0]),(16, #[8,0,0,11,0,0,0]),(4, #[0,9,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,12,13,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [8225,1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
end ShanDenseSearch.Fano2435.Rep11
