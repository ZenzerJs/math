import F2435Rep11C34
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p153 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,10]),(3, #[3,6,9,0,0,0,0]),(12, #[0,4,0,0,0,0,0]),(4, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,7,0,0,0,0,0]),(12, #[0,0,0,8,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,12]),(9, #[0,0,0,0,0,0,0])]
theorem q153 : FanoMRV.check 4 (block ps) p153 18 0 [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_153 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q153
def p154 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,10]),(3, #[3,6,7,0,0,0,0]),(8, #[0,4,0,0,0,0,0]),(4, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,8,0,0,0,0]),(8, #[0,0,0,9,0,0,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0])]
theorem q154 : FanoMRV.check 4 (block ps) p154 18 0 [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_154 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q154
def p155 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,5,0]),(5, #[0,0,0,0,0,3,0]),(12, #[0,0,0,0,0,0,4]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0])]
theorem q155 : FanoMRV.check 4 (block ps) p155 18 0 [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_155 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q155
theorem s11_152 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_153 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,208,2312,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s11_154 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_155 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep11
