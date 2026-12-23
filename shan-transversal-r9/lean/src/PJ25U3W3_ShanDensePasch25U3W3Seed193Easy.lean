import PJ25U3W3_ShanDensePasch25U3W3Seed193Core

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R0Color {a : Mask} (ha : a ∈ ([266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210] : List Mask)) :
    ∃ m ∈ ([266] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8449] : List Mask).map (renameMask f)).Perm [3073,4609,8449] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_193_R0Suffix266 :
    let old := p24U5Old [193] [3073,4609,8449,266]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_193_R0Suffix266

theorem PaschCompletion.p25U3W3_193_R0Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8449] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R0Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R0Suffix266

#print axioms PaschCompletion.p25U3W3_193_R0Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R2Color {a : Mask} (ha : a ∈ ([1034,2058,1036,2060,1096,2120,1160,2184] : List Mask)) :
    ∃ m ∈ ([1034] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8456] : List Mask).map (renameMask f)).Perm [3073,4616,8456] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_193_R2Suffix1034 :
    let old := p24U5Old [193] [3073,4616,8456,1034]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_193_R2Suffix1034

theorem PaschCompletion.p25U3W3_193_R2Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8456] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [1034,2058,1036,2060,1096,2120,1160,2184]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R2Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R2Suffix1034

#print axioms PaschCompletion.p25U3W3_193_R2Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R4Color {a : Mask} (ha : a ∈ ([266,8202,290,8226,268,8204,292,8228,328,8264] : List Mask)) :
    ∃ m ∈ ([392,290] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3080,4616,8464] : List Mask).map (renameMask f)).Perm [3080,4616,8464] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨392,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,7,6,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨392,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,7,6,3,4,5,1,2,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨392,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨392,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨392,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨392,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_193_R4Suffix392 :
    let old := p24U5Old [193] [3080,4616,8464,392]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_193_R4Suffix392

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_193_R4Suffix290 :
    let old := p24U5Old [193] [3080,4616,8464,290]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_193_R4Suffix290

theorem PaschCompletion.p25U3W3_193_R4Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3080,4616,8464] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [266,8202,290,8226,268,8204,292,8228,328,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R4Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R4Suffix392
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R4Suffix290

#print axioms PaschCompletion.p25U3W3_193_R4Excluded
end ShanDenseSemantics.PJ25U3W3
