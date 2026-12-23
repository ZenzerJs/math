import F2435Rep9C13
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s9_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p62 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q62 : FanoMRV.check 4 (block ps) p62 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q62
def p65 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,0,0]),(15, #[3,0,0,0,12,0,0]),(9, #[0,0,0,0,4,5,9]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,6,0]),(4, #[7,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,10,0,0,0]),(12, #[0,0,0,0,0,0,11]),(4, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,13,15]),(4, #[0,0,0,0,0,14,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,16,0]),(5, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [274,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [274,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
def p66 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [2066,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2066,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
def p67 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,8,0]),(4, #[3,6,0,0,0,0,0]),(3, #[4,0,0,0,0,5,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,7,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[9,0,0,0,0,0,0]),(4, #[10,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q67 : FanoMRV.check 4 (block ps) p67 18 0 [4114,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4114,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q67
def p68 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,2]),(3, #[3,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [8210,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8210,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
end ShanDenseSearch.Fano2435.Rep9
