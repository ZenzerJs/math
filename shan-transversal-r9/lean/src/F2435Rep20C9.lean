import F2435Rep20C8
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [592,2568,1540,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1540,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1540,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1540,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1540,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1540,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1540,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1540,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · exact s20_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [592,2568,1540,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1540,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p45 : FanoMRV.Plan := #[(3, #[2,8,0,0,11,0,0]),(4, #[0,3,6,0,0,0,0]),(11, #[0,4,0,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,7]),(10, #[0,0,0,0,0,0,0]),(4, #[9,0,10,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[12,17,0,0,18,0,0]),(14, #[13,0,0,0,0,15,0]),(4, #[0,0,14,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,16,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[19,0,0,0,0,0,0]),(13, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [608,2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
def p46 : FanoMRV.Plan := #[(3, #[2,6,0,0,0,0,0]),(12, #[0,0,0,0,0,3,4]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0])]
theorem q46 : FanoMRV.check 4 (block ps) p46 18 0 [4192,2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q46
end ShanDenseSearch.Fano2435.Rep20
