import PJ25U3W1_ShanDensePasch25U3W1Seed193R0Nums0
import PJ25U3W1_ShanDensePasch25U3W1Seed193R0Nums1
import PJ25U3W1_ShanDensePasch25U3W1Seed193R0Nums2
import PJ25U3W1_ShanDensePasch25U3W1Seed193R0Nums3
import PJ25U3W1_ShanDensePasch25U3W1Seed193R0Nums4

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A522A532Color {a : Mask} (ha : a ∈ ([4132,322,1090,4162,8258,386,1154,4226,8322] : List Mask)) :
    ∃ m ∈ ([4132,322,1090,4162,8258] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,522,532] : List Mask).map (renameMask f)).Perm [3073,265,522,532] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)











theorem PaschCompletion.p25U3W1_193_R0A265A522A532Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,522,532] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [4132,322,1090,4162,8258,386,1154,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A522A532Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A532Suffix4132
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A532Suffix322
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A532Suffix1090
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A532Suffix4162
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A532Suffix8258

#print axioms PaschCompletion.p25U3W1_193_R0A265A522A532Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A522A4116Color {a : Mask} (ha : a ∈ ([4130,322,2114,4162,8258,386,2178,4226,8322] : List Mask)) :
    ∃ m ∈ ([4130,322,2114,4162,8258] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,522,4116] : List Mask).map (renameMask f)).Perm [3073,265,522,4116] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)











theorem PaschCompletion.p25U3W1_193_R0A265A522A4116Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,522,4116] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [4130,322,2114,4162,8258,386,2178,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A522A4116Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A4116Suffix4130
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A4116Suffix322
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A4116Suffix2114
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A4116Suffix4162
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A4116Suffix8258

#print axioms PaschCompletion.p25U3W1_193_R0A265A522A4116Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A522A1096Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1168,2192] : List Mask)) :
    ∃ m ∈ ([532,4116,1168,2192] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,522,1096] : List Mask).map (renameMask f)).Perm [3073,265,522,1096] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p25U3W1_193_R0A265A522A1096Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,522,1096] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1168,2192]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A522A1096Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A1096Suffix532
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A1096Suffix4116
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A1096Suffix1168
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A1096Suffix2192

#print axioms PaschCompletion.p25U3W1_193_R0A265A522A1096Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A522A2120Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1168,2192] : List Mask)) :
    ∃ m ∈ ([532,4116,1168,2192] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,522,2120] : List Mask).map (renameMask f)).Perm [3073,265,522,2120] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p25U3W1_193_R0A265A522A2120Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,522,2120] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1168,2192]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A522A2120Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A2120Suffix532
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A2120Suffix4116
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A2120Suffix1168
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A2120Suffix2192

#print axioms PaschCompletion.p25U3W1_193_R0A265A522A2120Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A522A4168Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,656,4240] : List Mask)) :
    ∃ m ∈ ([532,656] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,522,4168] : List Mask).map (renameMask f)).Perm [3073,265,522,4168] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,5,4,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p25U3W1_193_R0A265A522A4168Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,522,4168] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,656,4240]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A522A4168Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A4168Suffix532
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522A4168Suffix656

#print axioms PaschCompletion.p25U3W1_193_R0A265A522A4168Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A522Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1096,2120,4168,8264] : List Mask)) :
    ∃ m ∈ ([532,4116,1096,2120,4168,8264] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,522] : List Mask).map (renameMask f)).Perm [3073,265,522] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A522Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,522] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1096,2120,4168,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A522Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W1_193_R0A265A522A532Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A522A4116Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A522A1096Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A522A2120Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A522A4168Excluded hw' hv' hSub
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A522Suffix8264

#print axioms PaschCompletion.p25U3W1_193_R0A265A522Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A1034A1044Color {a : Mask} (ha : a ∈ ([322,578,2114,8258,386,642,2178,8322,274,530,2066,4114,8210] : List Mask)) :
    ∃ m ∈ ([322,578,2114,8258,274,530,2066,4114,8210] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,1034,1044] : List Mask).map (renameMask f)).Perm [3073,265,1034,1044] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W1_193_R0A265A1034A1044Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,1034,1044] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [322,578,2114,8258,386,642,2178,8322,274,530,2066,4114,8210]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A1034A1044Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix322
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix578
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix2114
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix8258
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix274
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix530
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix2066
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix4114
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A1044Suffix8210

#print axioms PaschCompletion.p25U3W1_193_R0A265A1034A1044Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A1034A2068Color {a : Mask} (ha : a ∈ ([322,2114,4162,8258,386,2178,4226,8322,584,2120,4168,8264] : List Mask)) :
    ∃ m ∈ ([322,2114,4162,8258,584,2120,4168,8264] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,1034,2068] : List Mask).map (renameMask f)).Perm [3073,265,1034,2068] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W1_193_R0A265A1034A2068Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,1034,2068] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [322,2114,4162,8258,386,2178,4226,8322,584,2120,4168,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A1034A2068Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix322
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix2114
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix4162
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix8258
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix584
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix2120
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix4168
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2068Suffix8264

#print axioms PaschCompletion.p25U3W1_193_R0A265A1034A2068Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A1034A322Color {a : Mask} (ha : a ∈ ([1044,2068,1060,2084,530,2066,4114,8210] : List Mask)) :
    ∃ m ∈ ([1044,2068,530,2066,4114,8210] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,1034,322] : List Mask).map (renameMask f)).Perm [3073,265,1034,322] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A1034A322Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,1034,322] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [1044,2068,1060,2084,530,2066,4114,8210]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A1034A322Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A322Suffix1044
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A322Suffix2068
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A322Suffix530
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A322Suffix2066
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A322Suffix4114
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A322Suffix8210

#print axioms PaschCompletion.p25U3W1_193_R0A265A1034A322Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A1034A2114Color {a : Mask} (ha : a ∈ ([1044,2068,1060,2084,386,642,4226,8322] : List Mask)) :
    ∃ m ∈ ([1044,2068,386,642,4226,8322] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,1034,2114] : List Mask).map (renameMask f)).Perm [3073,265,1034,2114] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨642,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4226,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A1034A2114Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,1034,2114] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [1044,2068,1060,2084,386,642,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A1034A2114Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2114Suffix1044
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2114Suffix2068
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2114Suffix386
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2114Suffix642
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2114Suffix4226
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A2114Suffix8322

#print axioms PaschCompletion.p25U3W1_193_R0A265A1034A2114Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A1034A8258Color {a : Mask} (ha : a ∈ ([1044,2068,1060,2084,274,530,2066,4114] : List Mask)) :
    ∃ m ∈ ([1044,2068,274,530,2066,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,1034,8258] : List Mask).map (renameMask f)).Perm [3073,265,1034,8258] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A1034A8258Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,1034,8258] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [1044,2068,1060,2084,274,530,2066,4114]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A1034A8258Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A8258Suffix1044
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A8258Suffix2068
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A8258Suffix274
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A8258Suffix530
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A8258Suffix2066
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034A8258Suffix4114

#print axioms PaschCompletion.p25U3W1_193_R0A265A1034A8258Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A1034Color {a : Mask} (ha : a ∈ ([1044,2068,1060,2084,322,578,2114,4162,8258] : List Mask)) :
    ∃ m ∈ ([1044,2068,322,578,2114,4162,8258] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,1034] : List Mask).map (renameMask f)).Perm [3073,265,1034] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W1_193_R0A265A1034Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,1034] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [1044,2068,1060,2084,322,578,2114,4162,8258]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A1034Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W1_193_R0A265A1034A1044Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A1034A2068Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A1034A322Excluded hw' hv' hSub
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034Suffix578
  · exact hNew.p25U3W1_193_R0A265A1034A2114Excluded hw' hv' hSub
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A1034Suffix4162
  · exact hNew.p25U3W1_193_R0A265A1034A8258Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W1_193_R0A265A1034Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A8202A1096A276Color {a : Mask} (ha : a ∈ ([8228,1184,2208,648,2184,4232] : List Mask)) :
    ∃ m ∈ ([8228,1184,2208,648,2184,4232] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,8202,1096,276] : List Mask).map (renameMask f)).Perm [3073,265,8202,1096,276] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨8228,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1184,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2208,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨648,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2184,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4232,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A8202A1096A276Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,8202,1096,276] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [8228,1184,2208,648,2184,4232]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A8202A1096A276Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096A276Suffix8228
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096A276Suffix1184
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096A276Suffix2208
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096A276Suffix648
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096A276Suffix2184
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096A276Suffix4232

#print axioms PaschCompletion.p25U3W1_193_R0A265A8202A1096A276Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A8202A1096Color {a : Mask} (ha : a ∈ ([276,8212,292,8228,274,530,1042,2066,4114] : List Mask)) :
    ∃ m ∈ ([276,8212,274,530,1042,2066,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,8202,1096] : List Mask).map (renameMask f)).Perm [3073,265,8202,1096] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W1_193_R0A265A8202A1096Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,8202,1096] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [276,8212,292,8228,274,530,1042,2066,4114]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A8202A1096Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W1_193_R0A265A8202A1096A276Excluded hw' hv' hSub
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096Suffix8212
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096Suffix274
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096Suffix530
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096Suffix1042
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096Suffix2066
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1096Suffix4114

#print axioms PaschCompletion.p25U3W1_193_R0A265A8202A1096Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A8202A578Color {a : Mask} (ha : a ∈ ([276,8212,292,8228,274,1042,2066,4114] : List Mask)) :
    ∃ m ∈ ([276,8212,274,1042,2066,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,8202,578] : List Mask).map (renameMask f)).Perm [3073,265,8202,578] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A8202A578Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,8202,578] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [276,8212,292,8228,274,1042,2066,4114]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A8202A578Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A578Suffix276
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A578Suffix8212
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A578Suffix274
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A578Suffix1042
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A578Suffix2066
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A578Suffix4114

#print axioms PaschCompletion.p25U3W1_193_R0A265A8202A578Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A8202A1090A4114Color {a : Mask} (ha : a ∈ ([290,546,2082,386,642,2178] : List Mask)) :
    ∃ m ∈ ([290,546,2082,386,642,2178] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,8202,1090,4114] : List Mask).map (renameMask f)).Perm [3073,265,8202,1090,4114] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨546,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨642,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A8202A1090A4114Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,8202,1090,4114] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [290,546,2082,386,642,2178]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A8202A1090A4114Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090A4114Suffix290
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090A4114Suffix546
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090A4114Suffix2082
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090A4114Suffix386
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090A4114Suffix642
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090A4114Suffix2178

#print axioms PaschCompletion.p25U3W1_193_R0A265A8202A1090A4114Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A8202A1090Color {a : Mask} (ha : a ∈ ([276,8212,292,8228,274,530,2066,4114] : List Mask)) :
    ∃ m ∈ ([276,8212,274,530,2066,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,8202,1090] : List Mask).map (renameMask f)).Perm [3073,265,8202,1090] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W1_193_R0A265A8202A1090Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,8202,1090] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [276,8212,292,8228,274,530,2066,4114]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A8202A1090Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090Suffix276
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090Suffix8212
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090Suffix274
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090Suffix530
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202A1090Suffix2066
  · exact hNew.p25U3W1_193_R0A265A8202A1090A4114Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W1_193_R0A265A8202A1090Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265A8202Color {a : Mask} (ha : a ∈ ([584,1096,2120,4168,648,1160,2184,4232,322,578,1090,2114,4162] : List Mask)) :
    ∃ m ∈ ([584,1096,322,578,1090] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265,8202] : List Mask).map (renameMask f)).Perm [3073,265,8202] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨584,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,7,6,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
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











theorem PaschCompletion.p25U3W1_193_R0A265A8202Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265,8202] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [584,1096,2120,4168,648,1160,2184,4232,322,578,1090,2114,4162]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265A8202Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202Suffix584
  · exact hNew.p25U3W1_193_R0A265A8202A1096Excluded hw' hv' hSub
  · exact p25U3W1_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W1_193_R0A265A8202Suffix322
  · exact hNew.p25U3W1_193_R0A265A8202A578Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A8202A1090Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W1_193_R0A265A8202Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0A265Color {a : Mask} (ha : a ∈ ([522,1034,2058,4106,8202,524,1036,2060,4108,8204,584,1096,2120,4168,8264] : List Mask)) :
    ∃ m ∈ ([522,1034,8202] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,265] : List Mask).map (renameMask f)).Perm [3073,265] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8202,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8202,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8202,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p25U3W1_193_R0A265Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073,265] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [522,1034,2058,4106,8202,524,1036,2060,4108,8204,584,1096,2120,4168,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0A265Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact hNew.p25U3W1_193_R0A265A522Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A1034Excluded hw' hv' hSub
  · exact hNew.p25U3W1_193_R0A265A8202Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W1_193_R0A265Excluded
end ShanDenseSemantics.PJ25U3W1

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W1_193_R0Color {a : Mask} (ha : a ∈ ([265,521,4105,8201,273,529,4113,8209,289,545,4129,8225] : List Mask)) :
    ∃ m ∈ ([265] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073] : List Mask).map (renameMask f)).Perm [3073] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,3,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,5,3,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,5,3,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,5,3,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p25U3W1_193Pack [0,1,2,4,5,3,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



theorem PaschCompletion.p25U3W1_193_R0Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([3073] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W1_193ForceAfter hv hX (by decide +kernel)
    (B := [265,521,4105,8201,273,529,4113,8209,289,545,4129,8225]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W1_193_R0Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W1_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact hNew.p25U3W1_193_R0A265Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W1_193_R0Excluded
end ShanDenseSemantics.PJ25U3W1
