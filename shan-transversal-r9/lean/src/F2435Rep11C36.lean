import F2435Rep11C35
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_151 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s11_152 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [208,2312,1544,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [208,2312,1544,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p158 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,10]),(3, #[3,6,9,0,0,0,0]),(13, #[0,4,0,0,0,0,0]),(4, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,7,0,0,0,0,0]),(13, #[0,0,0,8,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,11,0]),(9, #[0,0,0,0,0,0,12]),(8, #[0,0,0,0,0,0,0])]
theorem q158 : FanoMRV.check 4 (block ps) p158 18 0 [138,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_158 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q158
def p159 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,10]),(3, #[3,6,7,0,0,0,0]),(9, #[0,4,0,0,0,0,0]),(4, #[0,5,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,8,0,0,0,0]),(9, #[0,0,0,9,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0])]
theorem q159 : FanoMRV.check 4 (block ps) p159 18 0 [4106,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_159 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q159
def p160 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,5,0]),(6, #[0,0,0,0,0,3,0]),(13, #[0,0,0,0,0,0,4]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(8, #[0,0,0,0,0,0,0])]
theorem q160 : FanoMRV.check 4 (block ps) p160 18 0 [8202,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_160 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q160
end ShanDenseSearch.Fano2435.Rep11
