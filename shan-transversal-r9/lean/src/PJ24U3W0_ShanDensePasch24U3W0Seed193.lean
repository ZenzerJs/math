import PJ24U3W0_ShanDensePasch24U3W0Seed193Nums0
import PJ24U3W0_ShanDensePasch24U3W0Seed193Nums1
import PJ24U3W0_ShanDensePasch24U3W0Seed193Nums2

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A532A8264Color {a : Mask} (ha : a ∈ ([4130,4132,416,8352] : List Mask)) :
    ∃ m ∈ ([4130,4132,416,8352] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,532,8264] : List Mask).map (renameMask f)).Perm [265,522,532,8264] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨416,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8352,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A522A532A8264Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,532,8264] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [4130,4132,416,8352]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A532A8264Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532A8264Suffix4130
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532A8264Suffix4132
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532A8264Suffix416
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532A8264Suffix8352

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A532A8264Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A532Color {a : Mask} (ha : a ∈ ([4132,1096,2120,4168,8264,1160,2184,4232,8328] : List Mask)) :
    ∃ m ∈ ([4132,1096,2120,4168,8264] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,532] : List Mask).map (renameMask f)).Perm [265,522,532] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)











theorem PaschCompletion.p24U3W0_193_R0A265A522A532Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,532] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [4132,1096,2120,4168,8264,1160,2184,4232,8328]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A532Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532Suffix4132
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532Suffix1096
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532Suffix2120
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A532Suffix4168
  · exact hNew.p24U3W0_193_R0A265A522A532A8264Excluded hw' hv' hSub

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A532Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A4116A8264Color {a : Mask} (ha : a ∈ ([4130,548,400,8336] : List Mask)) :
    ∃ m ∈ ([4130,548,400,8336] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,4116,8264] : List Mask).map (renameMask f)).Perm [265,522,4116,8264] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨548,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨400,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8336,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A522A4116A8264Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,4116,8264] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [4130,548,400,8336]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A4116A8264Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116A8264Suffix4130
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116A8264Suffix548
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116A8264Suffix400
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116A8264Suffix8336

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A4116A8264Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A4116Color {a : Mask} (ha : a ∈ ([4130,1096,2120,4168,8264,1160,2184,4232,8328] : List Mask)) :
    ∃ m ∈ ([4130,1096,2120,4168,8264] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,4116] : List Mask).map (renameMask f)).Perm [265,522,4116] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)











theorem PaschCompletion.p24U3W0_193_R0A265A522A4116Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,4116] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [4130,1096,2120,4168,8264,1160,2184,4232,8328]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A4116Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116Suffix4130
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116Suffix1096
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116Suffix2120
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4116Suffix4168
  · exact hNew.p24U3W0_193_R0A265A522A4116A8264Excluded hw' hv' hSub

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A4116Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A1096Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1168,2192] : List Mask)) :
    ∃ m ∈ ([532,2192] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,1096] : List Mask).map (renameMask f)).Perm [265,522,1096] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,5,4,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p24U3W0_193_R0A265A522A1096Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,1096] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1168,2192]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A1096Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A1096Suffix532
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A1096Suffix2192

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A1096Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A2120Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1168,2192] : List Mask)) :
    ∃ m ∈ ([532,1168] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,2120] : List Mask).map (renameMask f)).Perm [265,522,2120] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,5,4,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p24U3W0_193_R0A265A522A2120Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,2120] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1168,2192]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A2120Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A2120Suffix532
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A2120Suffix1168

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A2120Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A4168Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,656,4240] : List Mask)) :
    ∃ m ∈ ([532,656] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,4168] : List Mask).map (renameMask f)).Perm [265,522,4168] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,5,4,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p24U3W0_193_R0A265A522A4168Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,4168] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,656,4240]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A4168Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4168Suffix532
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A4168Suffix656

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A4168Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A8264A532Color {a : Mask} (ha : a ∈ ([4130,4132,416,8352] : List Mask)) :
    ∃ m ∈ ([4130,4132,416,8352] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,8264,532] : List Mask).map (renameMask f)).Perm [265,522,8264,532] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨416,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8352,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A522A8264A532Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,8264,532] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [4130,4132,416,8352]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A8264A532Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A532Suffix4130
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A532Suffix4132
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A532Suffix416
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A532Suffix8352

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A8264A532Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A8264A4116Color {a : Mask} (ha : a ∈ ([4130,548,400,8336] : List Mask)) :
    ∃ m ∈ ([4130,548,400,8336] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,8264,4116] : List Mask).map (renameMask f)).Perm [265,522,8264,4116] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨548,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨400,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8336,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A522A8264A4116Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,8264,4116] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [4130,548,400,8336]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A8264A4116Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A4116Suffix4130
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A4116Suffix548
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A4116Suffix400
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264A4116Suffix8336

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A8264A4116Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522A8264Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,400,8336] : List Mask)) :
    ∃ m ∈ ([532,4116,400,8336] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522,8264] : List Mask).map (renameMask f)).Perm [265,522,8264] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨400,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8336,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A522A8264Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522,8264] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,400,8336]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522A8264Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact hNew.p24U3W0_193_R0A265A522A8264A532Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A522A8264A4116Excluded hw' hv' hSub
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264Suffix400
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A522A8264Suffix8336

#print axioms PaschCompletion.p24U3W0_193_R0A265A522A8264Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A522Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1096,2120,4168,8264] : List Mask)) :
    ∃ m ∈ ([532,4116,1096,2120,4168,8264] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,522] : List Mask).map (renameMask f)).Perm [265,522] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8264,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p24U3W0_193_R0A265A522Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,522] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1096,2120,4168,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A522Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p24U3W0_193_R0A265A522A532Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A522A4116Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A522A1096Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A522A2120Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A522A4168Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A522A8264Excluded hw' hv' hSub

#print axioms PaschCompletion.p24U3W0_193_R0A265A522Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A8202A524A4114Color {a : Mask} (ha : a ∈ ([1096,2120,4168,1160,2184,4232] : List Mask)) :
    ∃ m ∈ ([1096,2120,4168] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,8202,524,4114] : List Mask).map (renameMask f)).Perm [265,8202,524,4114] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p24U3W0_193_R0A265A8202A524A4114Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,8202,524,4114] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [1096,2120,4168,1160,2184,4232]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A8202A524A4114Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A4114Suffix1096
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A4114Suffix2120
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A4114Suffix4168

#print axioms PaschCompletion.p24U3W0_193_R0A265A8202A524A4114Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A8202A524A276Color {a : Mask} (ha : a ∈ ([1092,2116,4164,8260,1156,2180,4228,8324] : List Mask)) :
    ∃ m ∈ ([1092,2116,4164,8260] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,8202,524,276] : List Mask).map (renameMask f)).Perm [265,8202,524,276] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4164,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8260,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4164,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8260,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A8202A524A276Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,8202,524,276] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [1092,2116,4164,8260,1156,2180,4228,8324]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A8202A524A276Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A276Suffix1092
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A276Suffix2116
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A276Suffix4164
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A276Suffix8260

#print axioms PaschCompletion.p24U3W0_193_R0A265A8202A524A276Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A8202A524A8212Color {a : Mask} (ha : a ∈ ([324,1092,2116,4164,388,1156,2180,4228] : List Mask)) :
    ∃ m ∈ ([324,1092,2116,4164] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,8202,524,8212] : List Mask).map (renameMask f)).Perm [265,8202,524,8212] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨324,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4164,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨324,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4164,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A8202A524A8212Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,8202,524,8212] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [324,1092,2116,4164,388,1156,2180,4228]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A8202A524A8212Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A8212Suffix324
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A8212Suffix1092
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A8212Suffix2116
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524A8212Suffix4164

#print axioms PaschCompletion.p24U3W0_193_R0A265A8202A524A8212Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A8202A524Color {a : Mask} (ha : a ∈ ([530,4114,546,4130,276,8212] : List Mask)) :
    ∃ m ∈ ([530,4114,276,8212] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,8202,524] : List Mask).map (renameMask f)).Perm [265,8202,524] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨530,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p24U3W0_193_R0A265A8202A524Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,8202,524] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [530,4114,546,4130,276,8212]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A8202A524Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A524Suffix530
  · exact hNew.p24U3W0_193_R0A265A8202A524A4114Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A8202A524A276Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A8202A524A8212Excluded hw' hv' hSub

#print axioms PaschCompletion.p24U3W0_193_R0A265A8202A524Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A8202A584Color {a : Mask} (ha : a ∈ ([276,8212,292,8228,274,530,1042,2066,4114] : List Mask)) :
    ∃ m ∈ ([276,8212,274,530,1042,2066,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,8202,584] : List Mask).map (renameMask f)).Perm [265,8202,584] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨276,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨530,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p24U3W0_193_R0A265A8202A584Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,8202,584] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [276,8212,292,8228,274,530,1042,2066,4114]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A8202A584Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A584Suffix276
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A584Suffix8212
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A584Suffix274
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A584Suffix530
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A584Suffix1042
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A584Suffix2066
  · exact p24U3W0_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p24U3W0_193_R0A265A8202A584Suffix4114

#print axioms PaschCompletion.p24U3W0_193_R0A265A8202A584Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265A8202Color {a : Mask} (ha : a ∈ ([524,1036,2060,4108,584,1096,2120,4168,648,1160,2184,4232] : List Mask)) :
    ∃ m ∈ ([524,584] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265,8202] : List Mask).map (renameMask f)).Perm [265,8202] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨524,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨524,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨524,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨524,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨584,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,7,6,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p24U3W0_193_R0A265A8202Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265,8202] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [524,1036,2060,4108,584,1096,2120,4168,648,1160,2184,4232]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265A8202Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact hNew.p24U3W0_193_R0A265A8202A524Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A8202A584Excluded hw' hv' hSub

#print axioms PaschCompletion.p24U3W0_193_R0A265A8202Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0A265Color {a : Mask} (ha : a ∈ ([522,1034,2058,4106,8202,524,1036,2060,4108,8204,584,1096,2120,4168,8264] : List Mask)) :
    ∃ m ∈ ([522,8202] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([265] : List Mask).map (renameMask f)).Perm [265] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8202,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,2,1,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,2,1,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,2,1,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8202,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8202,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





theorem PaschCompletion.p24U3W0_193_R0A265Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([265] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [522,1034,2058,4106,8202,524,1036,2060,4108,8204,584,1096,2120,4168,8264]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0A265Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact hNew.p24U3W0_193_R0A265A522Excluded hw' hv' hSub
  · exact hNew.p24U3W0_193_R0A265A8202Excluded hw' hv' hSub

#print axioms PaschCompletion.p24U3W0_193_R0A265Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p24U3W0_193_R0Color {a : Mask} (ha : a ∈ ([265,521,1033,2057,4105,8201,273,529,1041,2065,4113,8209,289,545,1057,2081,4129,8225] : List Mask)) :
    ∃ m ∈ ([265] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([] : List Mask).map (renameMask f)).Perm [] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,3,5,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,3,5,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,3,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,5,3,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,5,3,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,5,3,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,5,3,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,5,3,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨265,by decide +kernel,?_⟩
    exact p24U3W0_193Pack [0,1,2,4,5,3,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



theorem PaschCompletion.p24U3W0_193_R0Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17)
    (hX : ([] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p24U3W0_193ForceAfter hv hX (by decide +kernel)
    (B := [265,521,1033,2057,4105,8201,273,529,1041,2065,4113,8209,289,545,1057,2081,4129,8225]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p24U3W0_193_R0Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p24U3W0_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact hNew.p24U3W0_193_R0A265Excluded hw' hv' hSub

#print axioms PaschCompletion.p24U3W0_193_R0Excluded
end ShanDenseSemantics.PJ24U3W0

namespace ShanDenseSemantics.PJ24U3W0

theorem PaschCompletion.no24U3W0Seed193 {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 0)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17) : False := by
  exact h.p24U3W0_193_R0Excluded hw hv (by simp)

#print axioms PaschCompletion.no24U3W0Seed193
end ShanDenseSemantics.PJ24U3W0
