import F2435Rep18C10
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q48 : FanoMRV.check 4 (block ps) p48 18 0 [2144,592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q48
def p49 : FanoMRV.Plan := #[(2, #[2,11,0,0,0,0,0]),(10, #[3,0,0,7,0,0,0]),(14, #[0,0,0,0,4,0,0]),(4, #[0,5,0,0,0,0,0]),(3, #[0,0,0,0,6,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(14, #[0,0,0,0,9,0,0]),(3, #[0,0,0,0,10,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,14,0,0]),(14, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q49 : FanoMRV.check 4 (block ps) p49 18 0 [4192,592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
theorem s18_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s18_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [592,2568,1540,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1540,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p51 : FanoMRV.Plan := #[(2, #[2,7,0,0,14,0,0]),(14, #[3,0,0,0,0,5,0]),(4, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,0,6,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[8,0,0,0,0,11,0]),(14, #[0,0,0,0,0,9,0]),(4, #[0,0,10,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[12,0,0,0,0,0,0]),(9, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[15,18,20,0,0,0,0]),(10, #[0,0,0,0,0,0,16]),(8, #[0,0,0,17,0,0,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,19]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [608,2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
def p52 : FanoMRV.Plan := #[(2, #[2,12,0,0,16,0,0]),(14, #[3,0,0,0,0,0,0]),(3, #[0,4,9,0,0,0,0]),(10, #[0,0,5,7,0,0,0]),(4, #[0,0,0,0,0,6,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,10,0,0,0,0]),(4, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,0]),(14, #[13,0,0,0,0,0,0]),(12, #[0,0,0,0,0,14,0]),(13, #[0,0,0,0,15,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[17,0,0,0,22,0,0]),(14, #[0,18,0,0,0,0,20]),(12, #[0,0,0,0,0,0,19]),(9, #[0,0,0,0,0,0,0]),(12, #[0,21,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [4192,2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
end ShanDenseSearch.Fano2435.Rep18
