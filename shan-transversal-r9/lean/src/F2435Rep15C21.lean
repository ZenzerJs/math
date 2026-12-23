import F2435Rep15C20
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [err] at ha
  · exact s15_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 4162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 4162 = false := by decide +kernel
    simp [err] at ha
  · exact s15_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p102 : FanoMRV.Plan := #[(16, #[0,0,0,2,0,0,8]),(8, #[3,0,0,5,0,0,0]),(9, #[0,0,0,0,0,0,4]),(12, #[0,0,0,0,0,0,0]),(13, #[6,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q102 : FanoMRV.check 4 (block ps) p102 18 0 [8464,268,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q102
def p103 : FanoMRV.Plan := #[(15, #[0,0,0,2,0,0,6]),(8, #[3,0,0,0,0,0,5]),(9, #[0,0,0,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q103 : FanoMRV.check 4 (block ps) p103 18 0 [8480,268,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_103 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q103
theorem s15_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · exact s15_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p104 : FanoMRV.Plan := #[(8, #[2,0,5,6,0,0,10]),(3, #[0,3,0,0,4,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(16, #[0,0,0,8,0,0,0]),(6, #[0,0,0,0,9,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(16, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep15
