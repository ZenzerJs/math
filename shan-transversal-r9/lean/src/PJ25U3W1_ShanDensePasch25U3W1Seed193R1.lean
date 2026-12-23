import PJ25U3W1_ShanDensePasch25U3W1Seed193R1Nums0

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R1A266A524Color {a : Mask} (ha : a ∈ ([530,4114,546,4130,276,8212] : List Mask)) :
    ∃ m ∈ ([276,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3080,266,524] : List Mask).map (renameMask f)).Perm [3080,266,524] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,5,4,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p25U3W1_193_R1A266A524Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3080,266,524] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [530,4114,546,4130,276,8212]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R1A266A524Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A524Suffix276
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A524Suffix4114

#print axioms PaschCompletion.p25U3W1_193_R1A266A524Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R1A266A530Color {a : Mask} (ha : a ∈ ([524,4108,336,1104,2128,4176,8272] : List Mask)) :
    ∃ m ∈ ([524,4108,336,1104,2128,4176,8272] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3080,266,530] : List Mask).map (renameMask f)).Perm [3080,266,530] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨524,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4108,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨336,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1104,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2128,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4176,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8272,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W1_193_R1A266A530Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3080,266,530] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [524,4108,336,1104,2128,4176,8272]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R1A266A530Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A530Suffix524
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A530Suffix4108
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A530Suffix336
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A530Suffix1104
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A530Suffix2128
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A530Suffix4176
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A530Suffix8272

#print axioms PaschCompletion.p25U3W1_193_R1A266A530Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R1A266A8210Color {a : Mask} (ha : a ∈ ([8204,578,1090,2114,4162,642,1154,2178,4226] : List Mask)) :
    ∃ m ∈ ([8204,578,1090] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3080,266,8210] : List Mask).map (renameMask f)).Perm [3080,266,8210] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨8204,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p25U3W1_193_R1A266A8210Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3080,266,8210] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [8204,578,1090,2114,4162,642,1154,2178,4226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R1A266A8210Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A8210Suffix8204
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A8210Suffix578
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266A8210Suffix1090

#print axioms PaschCompletion.p25U3W1_193_R1A266A8210Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R1A266Color {a : Mask} (ha : a ∈ ([524,4108,8204,530,1042,2066,4114,8210,546,1058,2082,4130,8226] : List Mask)) :
    ∃ m ∈ ([524,8204,530,1042,8210] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3080,266] : List Mask).map (renameMask f)).Perm [3080,266] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨524,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨524,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8204,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)











theorem PaschCompletion.p25U3W1_193_R1A266Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3080,266] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [524,4108,8204,530,1042,2066,4114,8210,546,1058,2082,4130,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R1A266Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W1_193_R1A266A524Excluded hw' hv' hSub
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266Suffix8204
  · exact hNew.p25U3W1_193_R1A266A530Excluded hw' hv' hSub
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R1A266Suffix1042
  · exact hNew.p25U3W1_193_R1A266A8210Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W1_193_R1A266Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R1Color {a : Mask} (ha : a ∈ ([266,522,4106,8202,268,524,4108,8204,328,584,4168,8264] : List Mask)) :
    ∃ m ∈ ([266] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3080] : List Mask).map (renameMask f)).Perm [3080] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



theorem PaschCompletion.p25U3W1_193_R1Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3080] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [266,522,4106,8202,268,524,4108,8204,328,584,4168,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R1Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact hNew.p25U3W1_193_R1A266Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W1_193_R1Excluded
end ShanDenseSemantics.PJ25U3W1
