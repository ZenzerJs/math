import PJ24U3W0_ShanDensePasch24U3W0Seed73Nums0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_73_R0Color {a : Mask} (ha : a ∈ ([274,530,1042,2066,4114,8210,290,546,1058,2082,4130,8226] : List Mask)) :
    ∃ m ∈ ([274] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([] : List Mask).map (renameMask f)).Perm [] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,4,5,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,4,5,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,5,4,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,5,4,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,5,4,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,5,4,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_73Pack [0,1,2,3,5,4,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



theorem PaschCompletion.p24U3W0_73_R0Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_73ForceAfter hv hX (by decide +kernel)
    (B := [274,530,1042,2066,4114,8210,290,546,1058,2082,4130,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_73_R0Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact p24U3W0_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_73_R0Suffix274

#print axioms PaschCompletion.p24U3W0_73_R0Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0

theorem PaschCompletion.no24U3W0Seed73 {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17) : False := by
  exact h.p24U3W0_73_R0Excluded hw hv (by simp)

#print axioms PaschCompletion.no24U3W0Seed73
end ShanDenseSemantics.PJ24U3W0
