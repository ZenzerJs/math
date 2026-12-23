import PJ25U3W3_ShanDensePasch25U3W3Seed73R3Nums0

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R3A530Color {a : Mask} (ha : a ∈ ([548,4132,644,4228,672,4256] : List Mask)) :
    ∃ m ∈ ([548,4132,644,4228,672,4256] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4609,8464,530] : List Mask).map (renameMask f)).Perm [3073,4609,8464,530] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨548,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4228,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨672,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4256,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W3_73_R3A530Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8464,530] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [548,4132,644,4228,672,4256]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R3A530Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3A530Suffix548
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3A530Suffix4132
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3A530Suffix644
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3A530Suffix4228
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3A530Suffix672
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3A530Suffix4256

#print axioms PaschCompletion.p25U3W3_73_R3A530Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R3Color {a : Mask} (ha : a ∈ ([530,1042,2066,4114,532,1044,2068,4116,386,642,1154,2178,4226,8322] : List Mask)) :
    ∃ m ∈ ([530,386,642] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4609,8464] : List Mask).map (renameMask f)).Perm [3073,4609,8464] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,2,1,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,2,1,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,2,1,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨642,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨642,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨642,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨642,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p25U3W3_73_R3Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8464] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [530,1042,2066,4114,532,1044,2068,4116,386,642,1154,2178,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R3Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact hNew.p25U3W3_73_R3A530Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3Suffix386
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R3Suffix642

#print axioms PaschCompletion.p25U3W3_73_R3Excluded
end ShanDenseSemantics.PJ25U3W3
