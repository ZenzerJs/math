import PJ25U3W3_ShanDensePasch25U3W3Seed73R4Nums0

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R4Color {a : Mask} (ha : a ∈ ([1042,2066,1058,2082,1090,2114,385,641,4225,8321] : List Mask)) :
    ∃ m ∈ ([1042,1090,385] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8450] : List Mask).map (renameMask f)).Perm [3073,4610,8450] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨385,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨385,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨385,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨385,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p25U3W3_73_R4Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8450] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1042,2066,1058,2082,1090,2114,385,641,4225,8321]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R4Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R4Suffix1042
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R4Suffix1090
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R4Suffix385

#print axioms PaschCompletion.p25U3W3_73_R4Excluded
end ShanDenseSemantics.PJ25U3W3
