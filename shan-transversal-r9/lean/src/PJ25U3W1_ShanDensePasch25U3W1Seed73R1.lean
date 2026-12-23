import PJ25U3W1_ShanDensePasch25U3W1Seed73R1Nums0

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_73_R1Color {a : Mask} (ha : a ∈ ([386,642,4226,8322,276,532,1044,2068,4116,8212] : List Mask)) :
    ∃ m ∈ ([386,276,1044] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3074] : List Mask).map (renameMask f)).Perm [3074] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p25U3W1_73_R1Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3074] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_73ForceAfter hv hX (by decide +kernel)
    (B := [386,642,4226,8322,276,532,1044,2068,4116,8212]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_73_R1Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact p25U3W1_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_73_R1Suffix386
  · exact p25U3W1_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_73_R1Suffix276
  · exact p25U3W1_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_73_R1Suffix1044

#print axioms PaschCompletion.p25U3W1_73_R1Excluded
end ShanDenseSemantics.PJ25U3W1
