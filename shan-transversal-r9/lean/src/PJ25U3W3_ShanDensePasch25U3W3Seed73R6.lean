import PJ25U3W3_ShanDensePasch25U3W3Seed73R6Nums0

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R6Color {a : Mask} (ha : a ∈ ([1042,2066,644,4228,290,1058,2082,8226,532,1044,2068,4116] : List Mask)) :
    ∃ m ∈ ([1042,644,290,1058,532,1044] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8464] : List Mask).map (renameMask f)).Perm [3073,4610,8464] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W3_73_R6Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8464] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1042,2066,644,4228,290,1058,2082,8226,532,1044,2068,4116]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R6Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R6Suffix1042
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R6Suffix644
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R6Suffix290
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R6Suffix1058
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R6Suffix532
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R6Suffix1044

#print axioms PaschCompletion.p25U3W3_73_R6Excluded
end ShanDenseSemantics.PJ25U3W3
