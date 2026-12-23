import F2435Rep23C6
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p41 : FanoMRV.Plan := #[(14, #[0,0,2,0,12,0,0]),(2, #[0,3,0,5,0,10,0]),(12, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,6]),(16, #[0,0,0,7,0,0,0]),(4, #[0,0,0,0,0,8,0]),(3, #[0,9,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,11]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,0,13,0,16,0]),(3, #[0,0,0,0,0,14,0]),(15, #[0,0,0,0,0,0,15]),(5, #[0,0,0,0,0,0,0]),(3, #[0,0,0,17,0,0,0]),(15, #[0,0,0,0,0,0,18]),(8, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [4162,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
theorem s23_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s23_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s23_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p42 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [2562,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
def p43 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [2564,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
def p44 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,11,0]),(16, #[0,0,0,0,0,3,0]),(2, #[4,7,9,0,0,0,0]),(3, #[0,5,6,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,10]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,12,0,0,0,0]),(2, #[13,16,18,0,0,0,0]),(3, #[0,14,15,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,17]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,19]),(13, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [2568,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
def p45 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [2592,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
end ShanDenseSearch.Fano2435.Rep23
