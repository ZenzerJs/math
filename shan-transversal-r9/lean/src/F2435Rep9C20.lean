import F2435Rep9C19
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · exact s9_76 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p93 : FanoMRV.Plan := #[(6, #[0,0,0,2,0,0,11]),(15, #[0,0,0,3,0,0,9]),(16, #[4,0,0,0,0,0,8]),(10, #[0,0,0,0,5,6,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,12,0,0,14]),(16, #[13,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[15,0,0,18,0,0,0]),(10, #[0,0,0,0,16,17,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q93 : FanoMRV.check 4 (block ps) p93 18 0 [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q93
def p94 : FanoMRV.Plan := #[(6, #[2,0,0,0,0,0,11]),(15, #[3,0,0,0,0,0,9]),(16, #[0,0,0,4,0,0,8]),(10, #[0,0,0,0,5,6,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[0,0,0,10,0,0,0]),(3, #[0,0,0,0,0,0,0]),(15, #[12,0,0,0,0,0,14]),(16, #[0,0,0,13,0,0,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,15,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q94 : FanoMRV.check 4 (block ps) p94 18 0 [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_94 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1041,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q94
def p95 : FanoMRV.Plan := #[(6, #[2,0,0,10,0,0,0]),(15, #[3,0,0,8,0,0,0]),(16, #[0,0,0,4,0,0,5]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,6,7,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,9]),(3, #[0,0,0,0,0,0,0]),(15, #[11,0,0,13,0,0,0]),(16, #[0,0,0,0,0,0,12]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,14,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q95 : FanoMRV.check 4 (block ps) p95 18 0 [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_95 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q95
end ShanDenseSearch.Fano2435.Rep9
