import PJ25U3W3_ShanDensePasch25U3W3Seed73R0Nums0

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R0Color {a : Mask} (ha : a ∈ ([322,578,1090,2114,4162,8258] : List Mask)) :
    ∃ m ∈ ([322] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4609,8449] : List Mask).map (renameMask f)).Perm [3073,4609,8449] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



theorem PaschCompletion.p25U3W3_73_R0Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8449] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [322,578,1090,2114,4162,8258]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R0Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R0Suffix322

#print axioms PaschCompletion.p25U3W3_73_R0Excluded
end ShanDenseSemantics.PJ25U3W3
