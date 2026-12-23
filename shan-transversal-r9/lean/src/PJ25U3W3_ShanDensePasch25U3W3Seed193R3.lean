import PJ25U3W3_ShanDensePasch25U3W3Seed193R3Nums0
import PJ25U3W3_ShanDensePasch25U3W3Seed193R3Nums1
import PJ25U3W3_ShanDensePasch25U3W3Seed193R3Nums2
import PJ25U3W3_ShanDensePasch25U3W3Seed193R3Nums3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A266A1096Color {a : Mask} (ha : a ∈ ([2060,8204,2184,8328,530,1042,2066,4114] : List Mask)) :
    ∃ m ∈ ([2060,8204,2184,8328,530,1042,2066,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,266,1096] : List Mask).map (renameMask f)).Perm [3073,4616,8464,266,1096] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨2060,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8204,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2184,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8328,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_193_R3A266A1096Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,266,1096] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [2060,8204,2184,8328,530,1042,2066,4114]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A266A1096Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix2060
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix8204
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix2184
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix8328
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix530
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix1042
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix2066
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1096Suffix4114

#print axioms PaschCompletion.p25U3W3_193_R3A266A1096Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A266A1042Color {a : Mask} (ha : a ∈ ([546,4130,8226,1096,2120,8264,1160,2184,8328] : List Mask)) :
    ∃ m ∈ ([546,4130,8226,1096,2120,8264] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,266,1042] : List Mask).map (renameMask f)).Perm [3073,4616,8464,266,1042] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨546,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W3_193_R3A266A1042Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,266,1042] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [546,4130,8226,1096,2120,8264,1160,2184,8328]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A266A1042Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1042Suffix546
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1042Suffix4130
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1042Suffix8226
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1042Suffix1096
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1042Suffix2120
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1042Suffix8264

#print axioms PaschCompletion.p25U3W3_193_R3A266A1042Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A266A1104Color {a : Mask} (ha : a ∈ ([292,8228,1160,2184,1036,2060,8204] : List Mask)) :
    ∃ m ∈ ([292,8228,1160,2184,1036,2060,8204] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,266,1104] : List Mask).map (renameMask f)).Perm [3073,4616,8464,266,1104] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨292,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8228,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1160,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2184,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1036,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2060,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8204,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W3_193_R3A266A1104Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,266,1104] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [292,8228,1160,2184,1036,2060,8204]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A266A1104Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1104Suffix292
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1104Suffix8228
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1104Suffix1160
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1104Suffix2184
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1104Suffix1036
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1104Suffix2060
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266A1104Suffix8204

#print axioms PaschCompletion.p25U3W3_193_R3A266A1104Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A266Color {a : Mask} (ha : a ∈ ([1096,2120,8264,1160,2184,8328,530,1042,2066,4114,592,1104,2128,4176] : List Mask)) :
    ∃ m ∈ ([1096,8264,530,1042,592,1104] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,266] : List Mask).map (renameMask f)).Perm [3073,4616,8464,266] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1104,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1104,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W3_193_R3A266Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,266] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [1096,2120,8264,1160,2184,8328,530,1042,2066,4114,592,1104,2128,4176]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A266Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_193_R3A266A1096Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266Suffix8264
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266Suffix530
  · exact hNew.p25U3W3_193_R3A266A1042Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A266Suffix592
  · exact hNew.p25U3W3_193_R3A266A1104Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_193_R3A266Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A1034A328Color {a : Mask} (ha : a ∈ ([2184,8328,608,4192,8288,290,546,4130,8226] : List Mask)) :
    ∃ m ∈ ([2184,8328,608,4192,8288,290,546,4130,8226] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,1034,328] : List Mask).map (renameMask f)).Perm [3073,4616,8464,1034,328] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨2184,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8328,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨608,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4192,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8288,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨546,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_193_R3A1034A328Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,1034,328] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [2184,8328,608,4192,8288,290,546,4130,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A1034A328Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix2184
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix8328
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix608
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix4192
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix8288
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix290
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix546
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix4130
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A328Suffix8226

#print axioms PaschCompletion.p25U3W3_193_R3A1034A328Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A1034A2120Color {a : Mask} (ha : a ∈ ([268,8204,1044,2068,392,8328] : List Mask)) :
    ∃ m ∈ ([268,1044,1168] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,1034,2120] : List Mask).map (renameMask f)).Perm [3073,4616,8464,1034,2120] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨268,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨268,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,12,10,11,9,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨268,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨268,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p25U3W3_193_R3A1034A2120Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,1034,2120] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [268,8204,1044,2068,392,8328]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A1034A2120Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A2120Suffix268
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A2120Suffix1044
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A2120Suffix1168

#print axioms PaschCompletion.p25U3W3_193_R3A1034A2120Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A1034A290Color {a : Mask} (ha : a ∈ ([265,8201,530,2066,4114,578,2114,4162,8258] : List Mask)) :
    ∃ m ∈ ([265,8201,530,2066,4114,578,2114,4162,8258] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,1034,290] : List Mask).map (renameMask f)).Perm [3073,4616,8464,1034,290] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8201,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_193_R3A1034A290Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,1034,290] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [265,8201,530,2066,4114,578,2114,4162,8258]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A1034A290Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix265
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix8201
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix530
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix2066
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix4114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix578
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix2114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix4162
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A290Suffix8258

#print axioms PaschCompletion.p25U3W3_193_R3A1034A290Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A1034A592Color {a : Mask} (ha : a ∈ ([1044,2068,672,4256,1168,2192,4240] : List Mask)) :
    ∃ m ∈ ([1044,2068,672,4256,1168,2192,4240] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,1034,592] : List Mask).map (renameMask f)).Perm [3073,4616,8464,1034,592] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨672,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4256,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4240,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W3_193_R3A1034A592Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,1034,592] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [1044,2068,672,4256,1168,2192,4240]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A1034A592Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A592Suffix1044
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A592Suffix2068
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A592Suffix672
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A592Suffix4256
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A592Suffix1168
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A592Suffix2192
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034A592Suffix4240

#print axioms PaschCompletion.p25U3W3_193_R3A1034A592Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3A1034Color {a : Mask} (ha : a ∈ ([328,2120,8264,392,2184,8328,290,546,4130,8226,592,1104,2128,4176] : List Mask)) :
    ∃ m ∈ ([328,2120,290,546,592,1104,2128] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464,1034] : List Mask).map (renameMask f)).Perm [3073,4616,8464,1034] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨328,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨328,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,12,10,11,9,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨328,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨328,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,13,12,10,11,9,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨546,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨546,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,12,10,11,9,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,12,10,11,9,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1104,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2128,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,12,10,11,9,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W3_193_R3A1034Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464,1034] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [328,2120,8264,392,2184,8328,290,546,4130,8226,592,1104,2128,4176]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3A1034Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_193_R3A1034A328Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R3A1034A2120Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R3A1034A290Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034Suffix546
  · exact hNew.p25U3W3_193_R3A1034A592Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034Suffix1104
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R3A1034Suffix2128

#print axioms PaschCompletion.p25U3W3_193_R3A1034Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R3Color {a : Mask} (ha : a ∈ ([266,1034,2058,8202,530,1042,2066,4114,268,1036,2060,8204,532,1044,2068,4116,328,1096,2120,8264] : List Mask)) :
    ∃ m ∈ ([266,1034] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4616,8464] : List Mask).map (renameMask f)).Perm [3073,4616,8464] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨266,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p25U3W3_193_R3Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4616,8464] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [266,1034,2058,8202,530,1042,2066,4114,268,1036,2060,8204,532,1044,2068,4116,328,1096,2120,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R3Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact hNew.p25U3W3_193_R3A266Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R3A1034Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_193_R3Excluded
end ShanDenseSemantics.PJ25U3W3
