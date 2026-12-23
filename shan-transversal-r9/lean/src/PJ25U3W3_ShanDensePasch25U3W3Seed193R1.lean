import PJ25U3W3_ShanDensePasch25U3W3Seed193R1Nums0
import PJ25U3W3_ShanDensePasch25U3W3Seed193R1Nums1
import PJ25U3W3_ShanDensePasch25U3W3Seed193R1Nums2
import PJ25U3W3_ShanDensePasch25U3W3Seed193R1Nums3
import PJ25U3W3_ShanDensePasch25U3W3Seed193R1Nums4
import PJ25U3W3_ShanDensePasch25U3W3Seed193R1Nums5
import PJ25U3W3_ShanDensePasch25U3W3Seed193R1Nums6

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A1096Color {a : Mask} (ha : a ∈ ([532,4116,1168,2192,1042,2066,4114,8210,290,1058,2082,8226] : List Mask)) :
    ∃ m ∈ ([532,2192,592,2066,2128,8210,290,608,2082,8226] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,1096] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,1096] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2128,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨608,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





















theorem PaschCompletion.p25U3W3_193_R1A522A273A1096Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,1096] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,1168,2192,1042,2066,4114,8210,290,1058,2082,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A1096Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix2192
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix592
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix2066
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix2128
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix8210
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix290
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix608
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix2082
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1096Suffix8226

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A1096Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A2120Color {a : Mask} (ha : a ∈ ([8225,532,4116,1168,2192,1042,2066,4114,8210] : List Mask)) :
    ∃ m ∈ ([8225,532,1168,1042,592,1104,8210] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,2120] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,2120] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨8225,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1104,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W3_193_R1A522A273A2120Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,2120] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [8225,532,4116,1168,2192,1042,2066,4114,8210]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A2120Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A2120Suffix8225
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A2120Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A2120Suffix1168
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A2120Suffix1042
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A2120Suffix592
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A2120Suffix1104
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A2120Suffix8210

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A2120Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A4168Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,656,4240,672,4256] : List Mask)) :
    ∃ m ∈ ([532,656,548,672] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,4168] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,4168] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨548,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨672,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨656,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨672,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨548,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p25U3W3_193_R1A522A273A4168Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,4168] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,656,4240,672,4256]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A4168Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A4168Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A4168Suffix656
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A4168Suffix548
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A4168Suffix672

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A4168Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A322A8225Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1160,2184,4232,1042,2066,4114,8210] : List Mask)) :
    ∃ m ∈ ([532,4116,548,4132,1160,2184,4232,1042,2066,4114,8210] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,322,8225] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,322,8225] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨548,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1160,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2184,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4232,by decide +kernel,?_⟩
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
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)























theorem PaschCompletion.p25U3W3_193_R1A522A273A322A8225Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,322,8225] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1160,2184,4232,1042,2066,4114,8210]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A322A8225Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix4116
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix548
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix4132
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix1160
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix2184
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix4232
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix1042
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix2066
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix4114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8225Suffix8210

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A322A8225Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A322A1042Color {a : Mask} (ha : a ∈ ([532,4116,2082,4130,8226,592,2128,4176,8272] : List Mask)) :
    ∃ m ∈ ([532,4116,2082,4130,8226,592,2128,4176,8272] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,322,1042] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,322,1042] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2128,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4176,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8272,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_193_R1A522A273A322A1042Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,322,1042] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,2082,4130,8226,592,2128,4176,8272]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A322A1042Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix4116
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix2082
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix4130
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix8226
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix592
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix2128
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix4176
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A1042Suffix8272

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A322A1042Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A322A8322Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1042,2066,4114,1058,2082,4130] : List Mask)) :
    ∃ m ∈ ([532,4116,548,4132,1042,2066,4114,1058,2082,4130] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,322,8322] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,322,8322] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨548,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4132,by decide +kernel,?_⟩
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
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





















theorem PaschCompletion.p25U3W3_193_R1A522A273A322A8322Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,322,8322] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1042,2066,4114,1058,2082,4130]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A322A8322Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix4116
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix548
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix4132
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix1042
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix2066
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix4114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix1058
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix2082
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322A8322Suffix4130

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A322A8322Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A322Color {a : Mask} (ha : a ∈ ([8225,532,4116,1042,2066,4114,8210,1154,2178,4226,8322] : List Mask)) :
    ∃ m ∈ ([8225,532,4116,1042,2066,4114,8210,1154,2178,4226,8322] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,322] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,322] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨8225,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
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
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1154,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)























theorem PaschCompletion.p25U3W3_193_R1A522A273A322Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,322] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [8225,532,4116,1042,2066,4114,8210,1154,2178,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A322Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_193_R1A522A273A322A8225Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix4116
  · exact hNew.p25U3W3_193_R1A522A273A322A1042Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix2066
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix4114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix8210
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix1154
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix2178
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A322Suffix4226
  · exact hNew.p25U3W3_193_R1A522A273A322A8322Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A322Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A1090Color {a : Mask} (ha : a ∈ ([1156,2066,4114,8210,290,2082,4130,8226,386,2178,4226,8322] : List Mask)) :
    ∃ m ∈ ([1156,2066,4114,8210,290,2082,4130,8226,386,2178,4226,8322] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,1090] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,1090] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

























theorem PaschCompletion.p25U3W3_193_R1A522A273A1090Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,1090] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [1156,2066,4114,8210,290,2082,4130,8226,386,2178,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A1090Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix1156
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix2066
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix4114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix8210
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix290
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix2082
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix4130
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix8226
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix386
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix2178
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix4226
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A1090Suffix8322

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A1090Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A8258A4232Color {a : Mask} (ha : a ∈ ([4116,4132,592,4176,608,4192] : List Mask)) :
    ∃ m ∈ ([4116,4132,592,4176,608,4192] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,8258,4232] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,8258,4232] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4176,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨608,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4192,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W3_193_R1A522A273A8258A4232Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,8258,4232] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [4116,4132,592,4176,608,4192]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A8258A4232Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A4232Suffix4116
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A4232Suffix4132
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A4232Suffix592
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A4232Suffix4176
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A4232Suffix608
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A4232Suffix4192

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A8258A4232Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A8258A2082Color {a : Mask} (ha : a ∈ ([1042,4114,1096,2120,4168,592,2128,4176] : List Mask)) :
    ∃ m ∈ ([1042,4114,1096,2120,4168,592,2128,4176] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,8258,2082] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,8258,2082] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨592,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2128,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4176,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_193_R1A522A273A8258A2082Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,8258,2082] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [1042,4114,1096,2120,4168,592,2128,4176]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A8258A2082Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix1042
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix4114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix1096
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix2120
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix4168
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix592
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix2128
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258A2082Suffix4176

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A8258A2082Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273A8258Color {a : Mask} (ha : a ∈ ([532,4116,548,4132,1160,2184,4232,290,1058,2082,4130] : List Mask)) :
    ∃ m ∈ ([532,4116,548,4132,1160,2184,4232,290,1058,2082,4130] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273,8258] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273,8258] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨548,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4132,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1160,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2184,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4232,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)























theorem PaschCompletion.p25U3W3_193_R1A522A273A8258Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273,8258] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,548,4132,1160,2184,4232,290,1058,2082,4130]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273A8258Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix4116
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix548
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix4132
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix1160
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix2184
  · exact hNew.p25U3W3_193_R1A522A273A8258A4232Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix290
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix1058
  · exact hNew.p25U3W3_193_R1A522A273A8258A2082Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273A8258Suffix4130

#print axioms PaschCompletion.p25U3W3_193_R1A522A273A8258Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A273Color {a : Mask} (ha : a ∈ ([1096,2120,4168,1160,2184,4232,322,1090,2114,4162,8258,386,1154,2178,4226,8322] : List Mask)) :
    ∃ m ∈ ([1096,2120,4168,322,1090,2114,4162,8258] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,273] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,273] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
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
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_193_R1A522A273Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,273] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [1096,2120,4168,1160,2184,4232,322,1090,2114,4162,8258,386,1154,2178,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A273Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_193_R1A522A273A1096Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1A522A273A2120Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1A522A273A4168Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1A522A273A322Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1A522A273A1090Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273Suffix2114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A273Suffix4162
  · exact hNew.p25U3W3_193_R1A522A273A8258Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_193_R1A522A273Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A274Color {a : Mask} (ha : a ∈ ([1090,2114,4162,8258,1154,2178,4226,8322] : List Mask)) :
    ∃ m ∈ ([1090,2114,4162,8258] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,274] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,274] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1090,by decide +kernel,?_⟩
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
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4162,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p25U3W3_193_R1A522A274Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,274] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [1090,2114,4162,8258,1154,2178,4226,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A274Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A274Suffix1090
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A274Suffix2114
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A274Suffix4162
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A274Suffix8258

#print axioms PaschCompletion.p25U3W3_193_R1A522A274Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A1042A4116Color {a : Mask} (ha : a ∈ ([4130,1120,4192,1184,4256] : List Mask)) :
    ∃ m ∈ ([4130,1120,4192] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,1042,4116] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,1042,4116] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4192,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4192,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)







theorem PaschCompletion.p25U3W3_193_R1A522A1042A4116Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,1042,4116] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [4130,1120,4192,1184,4256]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A1042A4116Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4116Suffix4130
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4116Suffix1120
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4116Suffix4192

#print axioms PaschCompletion.p25U3W3_193_R1A522A1042A4116Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A1042A4168Color {a : Mask} (ha : a ∈ ([532,4116,672,4256,290,2082,4130,8226] : List Mask)) :
    ∃ m ∈ ([532,4116,672,4256,290,2082,4130,8226] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,1042,4168] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,1042,4168] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨672,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4256,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4130,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_193_R1A522A1042A4168Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,1042,4168] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,672,4256,290,2082,4130,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A1042A4168Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix532
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix4116
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix672
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix4256
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix290
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix2082
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix4130
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042A4168Suffix8226

#print axioms PaschCompletion.p25U3W3_193_R1A522A1042A4168Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A1042Color {a : Mask} (ha : a ∈ ([532,4116,1096,2120,4168,1160,2184,4232] : List Mask)) :
    ∃ m ∈ ([532,4116,1096,2120,4168] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,1042] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,1042] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨532,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4116,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2120,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)











theorem PaschCompletion.p25U3W3_193_R1A522A1042Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,1042] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [532,4116,1096,2120,4168,1160,2184,4232]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A1042Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042Suffix532
  · exact hNew.p25U3W3_193_R1A522A1042A4116Excluded hw' hv' hSub
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042Suffix1096
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A1042Suffix2120
  · exact hNew.p25U3W3_193_R1A522A1042A4168Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_193_R1A522A1042Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522A4114Color {a : Mask} (ha : a ∈ ([4108,1096,2120,4168,1160,2184,4232,290,1058,2082,8226] : List Mask)) :
    ∃ m ∈ ([4108,1096,4168,290,1058] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522,4114] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522,4114] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨4108,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1096,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4168,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,7,6,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)











theorem PaschCompletion.p25U3W3_193_R1A522A4114Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522,4114] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [4108,1096,2120,4168,1160,2184,4232,290,1058,2082,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522A4114Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A4114Suffix4108
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A4114Suffix1096
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A4114Suffix4168
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A4114Suffix290
  · exact p25U3W3_193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_193_R1A522A4114Suffix1058

#print axioms PaschCompletion.p25U3W3_193_R1A522A4114Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1A522Color {a : Mask} (ha : a ∈ ([273,8209,289,8225,274,1042,2066,4114,8210,290,1058,2082,4130,8226] : List Mask)) :
    ∃ m ∈ ([273,274,1042,4114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456,522] : List Mask).map (renameMask f)).Perm [3073,4609,8456,522] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,5,4,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,5,4,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4114,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,5,4,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p25U3W3_193_R1A522Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456,522] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [273,8209,289,8225,274,1042,2066,4114,8210,290,1058,2082,4130,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1A522Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_193_R1A522A273Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1A522A274Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1A522A1042Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1A522A4114Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_193_R1A522Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_193_R1Color {a : Mask} (ha : a ∈ ([522,1034,2058,4106,524,1036,2060,4108,584,1096,2120,4168,648,1160,2184,4232] : List Mask)) :
    ∃ m ∈ ([522] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [193]).map (renameMask f)).Perm (paschPartialSeed [193]) ∧
      (([3073,4609,8456] : List Mask).map (renameMask f)).Perm [3073,4609,8456] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,2,1,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,1,2,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,2,1,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,2,1,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨522,by decide +kernel,?_⟩
    exact p25U3W3_193Pack [0,6,7,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



theorem PaschCompletion.p25U3W3_193_R1Excluded {H E : List Mask} (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4609,8456] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_193ForceAfter hv hX (by decide +kernel)
    (B := [522,1034,2058,4106,524,1036,2060,4108,584,1096,2120,4168,648,1160,2184,4232]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_193_R1Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_193MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact hNew.p25U3W3_193_R1A522Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_193_R1Excluded
end ShanDenseSemantics.PJ25U3W3
