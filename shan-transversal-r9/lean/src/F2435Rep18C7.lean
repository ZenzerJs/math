import F2435Rep18C6
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p34 : FanoMRV.Plan := #[(2, #[2,0,12,0,16,0,0]),(10, #[3,0,0,0,0,0,0]),(3, #[0,4,7,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,6,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,0,8,10,0,0,0]),(4, #[0,0,0,0,0,9,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,0]),(10, #[13,0,0,0,0,0,0]),(8, #[0,0,0,0,0,14,0]),(9, #[0,0,0,0,15,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[17,0,0,0,22,0,0]),(10, #[0,18,0,0,0,0,20]),(8, #[0,0,0,0,0,0,19]),(13, #[0,0,0,0,0,0,0]),(8, #[0,21,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [4192,2128,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
theorem s18_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · exact s18_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s18_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p36 : FanoMRV.Plan := #[(2, #[2,0,11,0,0,0,0]),(14, #[3,0,0,7,0,0,0]),(10, #[0,0,0,0,4,0,0]),(4, #[0,0,5,0,0,0,0]),(3, #[0,0,0,0,0,6,0]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(10, #[0,0,0,0,9,0,0]),(3, #[0,0,0,0,0,10,0]),(8, #[0,0,0,0,0,0,0]),(8, #[12,0,0,0,14,0,0]),(10, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [608,4176,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,4176,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p37 : FanoMRV.Plan := #[(2, #[2,0,12,0,0,15,0]),(10, #[3,0,0,0,0,0,0]),(3, #[0,4,7,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,6,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,8,10,0,0,0]),(4, #[0,0,0,0,9,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,11,0,0]),(8, #[0,0,0,0,0,0,0]),(10, #[13,0,0,0,0,0,0]),(8, #[0,0,0,0,14,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[16,0,0,0,21,0,0]),(10, #[0,17,0,0,0,0,19]),(12, #[0,0,18,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,20,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [2144,4176,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,4176,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
end ShanDenseSearch.Fano2435.Rep18
