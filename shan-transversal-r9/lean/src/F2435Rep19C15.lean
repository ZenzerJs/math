import F2435Rep19C14
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s19_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s19_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s19_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p67 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q67 : FanoMRV.check 4 (block ps) p67 18 0 [2562,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q67
def p68 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [2564,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
def p70 : FanoMRV.Plan := #[(16, #[0,0,0,0,0,2,0]),(3, #[3,12,14,0,0,0,0]),(2, #[0,4,8,0,0,0,0]),(8, #[5,0,0,0,0,0,7]),(12, #[0,0,0,0,0,6,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[9,0,0,0,0,11,0]),(12, #[0,0,0,0,0,0,10]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,13]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q70 : FanoMRV.check 4 (block ps) p70 18 0 [2128,2568,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q70
def p71 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,0,0]),(3, #[3,12,14,0,0,0,0]),(2, #[0,4,8,0,0,0,0]),(14, #[0,0,0,5,0,0,0]),(4, #[0,0,6,0,0,0,0]),(10, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,9,0,0,0]),(4, #[0,10,0,0,0,0,0]),(14, #[0,0,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,13]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [4176,2568,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
end ShanDenseSearch.Fano2435.Rep19
