import PJ25U3W3_ShanDensePasch25U3W3Seed73R5Nums0
import PJ25U3W3_ShanDensePasch25U3W3Seed73R5Nums1
import PJ25U3W3_ShanDensePasch25U3W3Seed73R5Nums2
import PJ25U3W3_ShanDensePasch25U3W3Seed73R5Nums3
import PJ25U3W3_ShanDensePasch25U3W3Seed73R5Nums4
import PJ25U3W3_ShanDensePasch25U3W3Seed73R5Nums5
import PJ25U3W3_ShanDensePasch25U3W3Seed73R5Nums6

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A273A1034A2178Color {a : Mask} (ha : a ∈ ([8210,290,8226,644,1156,648,4232] : List Mask)) :
    ∃ m ∈ ([8210,290,8226,644,1156,648,4232] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,273,1034,2178] : List Mask).map (renameMask f)).Perm [3073,4610,8456,273,1034,2178] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨648,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4232,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W3_73_R5A273A1034A2178Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,273,1034,2178] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [8210,290,8226,644,1156,648,4232]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A273A1034A2178Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A2178Suffix8210
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A2178Suffix290
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A2178Suffix8226
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A2178Suffix644
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A2178Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A2178Suffix648
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A2178Suffix4232

#print axioms PaschCompletion.p25U3W3_73_R5A273A1034A2178Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A273A1034A580Color {a : Mask} (ha : a ∈ ([2066,8210,290,8226,416,672,1184] : List Mask)) :
    ∃ m ∈ ([2066,8210,290,8226,416,672,1184] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,273,1034,580] : List Mask).map (renameMask f)).Perm [3073,4610,8456,273,1034,580] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨416,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨672,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1184,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)















theorem PaschCompletion.p25U3W3_73_R5A273A1034A580Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,273,1034,580] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [2066,8210,290,8226,416,672,1184]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A273A1034A580Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A580Suffix2066
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A580Suffix8210
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A580Suffix290
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A580Suffix8226
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A580Suffix416
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A580Suffix672
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034A580Suffix1184

#print axioms PaschCompletion.p25U3W3_73_R5A273A1034A580Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A273A1034Color {a : Mask} (ha : a ∈ ([322,2114,8258,386,2178,8322,580,1092,2116,644,1156,2180] : List Mask)) :
    ∃ m ∈ ([322,2114,8258,386,2178,8322,580,1092,2116,644,1156,2180] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,273,1034] : List Mask).map (renameMask f)).Perm [3073,4610,8456,273,1034] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨580,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2180,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

























theorem PaschCompletion.p25U3W3_73_R5A273A1034Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,273,1034] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [322,2114,8258,386,2178,8322,580,1092,2116,644,1156,2180]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A273A1034Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix322
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix2114
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix8258
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix386
  · exact hNew.p25U3W3_73_R5A273A1034A2178Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix8322
  · exact hNew.p25U3W3_73_R5A273A1034A580Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix1092
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix2116
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix644
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1034Suffix2180

#print axioms PaschCompletion.p25U3W3_73_R5A273A1034Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A273A1058Color {a : Mask} (ha : a ∈ ([1044,2068,1156,2180,1168,2192,386,2178,8322] : List Mask)) :
    ∃ m ∈ ([1044,2068,1156,2180,1168,2192,386,2178,8322] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,273,1058] : List Mask).map (renameMask f)).Perm [3073,4610,8456,273,1058] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1044,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2068,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2180,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1168,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2192,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_73_R5A273A1058Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,273,1058] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1044,2068,1156,2180,1168,2192,386,2178,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A273A1058Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix1044
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix2068
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix2180
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix1168
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix2192
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix386
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix2178
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1058Suffix8322

#print axioms PaschCompletion.p25U3W3_73_R5A273A1058Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A273A1154Color {a : Mask} (ha : a ∈ ([2066,8210,1060,2084,1092,2116,290,2082,8226] : List Mask)) :
    ∃ m ∈ ([2066,8210,1060,2084,1092,2116,290,2082,8226] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,273,1154] : List Mask).map (renameMask f)).Perm [3073,4610,8456,273,1154] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1060,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2084,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_73_R5A273A1154Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,273,1154] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [2066,8210,1060,2084,1092,2116,290,2082,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A273A1154Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix2066
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix8210
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix1060
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix2084
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix1092
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix2116
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix290
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix2082
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1154Suffix8226

#print axioms PaschCompletion.p25U3W3_73_R5A273A1154Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A273A1156Color {a : Mask} (ha : a ∈ ([545,4129,1042,2066,1058,2082,1090,2114] : List Mask)) :
    ∃ m ∈ ([545,4129,1042,2066,1058,2082,1090,2114] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,273,1156] : List Mask).map (renameMask f)).Perm [3073,4610,8456,273,1156] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨545,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4129,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_73_R5A273A1156Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,273,1156] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [545,4129,1042,2066,1058,2082,1090,2114]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A273A1156Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix545
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix4129
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix1042
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix2066
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix1058
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix2082
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix1090
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273A1156Suffix2114

#print axioms PaschCompletion.p25U3W3_73_R5A273A1156Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A273Color {a : Mask} (ha : a ∈ ([1034,2058,290,1058,2082,8226,386,1154,2178,8322,644,1156,2180,4228] : List Mask)) :
    ∃ m ∈ ([1034,290,1058,8226,386,1154,8322,644,1156] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,273] : List Mask).map (renameMask f)).Perm [3073,4610,8456,273] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1154,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1154,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_73_R5A273Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,273] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1034,2058,290,1058,2082,8226,386,1154,2178,8322,644,1156,2180,4228]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A273Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_73_R5A273A1034Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273Suffix290
  · exact hNew.p25U3W3_73_R5A273A1058Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273Suffix8226
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273Suffix386
  · exact hNew.p25U3W3_73_R5A273A1154Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273Suffix8322
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A273Suffix644
  · exact hNew.p25U3W3_73_R5A273A1156Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_73_R5A273Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A529A1034A2066Color {a : Mask} (ha : a ∈ ([386,8322,1060,2084,1156,2180,1184,2208] : List Mask)) :
    ∃ m ∈ ([386,8322,1060,2084,1156,2180,1184,2208] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,529,1034,2066] : List Mask).map (renameMask f)).Perm [3073,4610,8456,529,1034,2066] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1060,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2084,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2180,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1184,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2208,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_73_R5A529A1034A2066Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,529,1034,2066] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [386,8322,1060,2084,1156,2180,1184,2208]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A529A1034A2066Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix386
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix8322
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix1060
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix2084
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix2180
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix1184
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A2066Suffix2208

#print axioms PaschCompletion.p25U3W3_73_R5A529A1034A2066Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A529A1034A580Color {a : Mask} (ha : a ∈ ([274,2066,8210,290,2082,8226,322,2114,8258] : List Mask)) :
    ∃ m ∈ ([274,2066,8210,290,2082,8226,322,2114,8258] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,529,1034,580] : List Mask).map (renameMask f)).Perm [3073,4610,8456,529,1034,580] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2114,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8258,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_73_R5A529A1034A580Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,529,1034,580] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [274,2066,8210,290,2082,8226,322,2114,8258]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A529A1034A580Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix274
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix2066
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix8210
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix290
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix2082
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix8226
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix322
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix2114
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034A580Suffix8258

#print axioms PaschCompletion.p25U3W3_73_R5A529A1034A580Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A529A1034Color {a : Mask} (ha : a ∈ ([274,2066,8210,386,2178,8322,580,1092,2116,4164,644,1156,2180,4228] : List Mask)) :
    ∃ m ∈ ([274,2066,8210,386,2178,8322,580,1092,2116,4164,644,1156,2180,4228] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,529,1034] : List Mask).map (renameMask f)).Perm [3073,4610,8456,529,1034] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2066,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8210,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨580,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4164,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2180,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4228,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)





























theorem PaschCompletion.p25U3W3_73_R5A529A1034Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,529,1034] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [274,2066,8210,386,2178,8322,580,1092,2116,4164,644,1156,2180,4228]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A529A1034Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix274
  · exact hNew.p25U3W3_73_R5A529A1034A2066Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix8210
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix386
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix2178
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix8322
  · exact hNew.p25U3W3_73_R5A529A1034A580Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix1092
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix2116
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix4164
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix644
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix2180
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1034Suffix4228

#print axioms PaschCompletion.p25U3W3_73_R5A529A1034Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A529A386Color {a : Mask} (ha : a ∈ ([276,8212,1058,2082,8226,644,1156,2180,4228] : List Mask)) :
    ∃ m ∈ ([276,8212,1058,2082,8226,644,1156,2180,4228] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,529,386] : List Mask).map (renameMask f)).Perm [3073,4610,8456,529,386] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8212,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2082,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8226,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2180,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4228,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_73_R5A529A386Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,529,386] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [276,8212,1058,2082,8226,644,1156,2180,4228]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A529A386Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix276
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix8212
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix1058
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix2082
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix8226
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix644
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix2180
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A386Suffix4228

#print axioms PaschCompletion.p25U3W3_73_R5A529A386Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A529A580Color {a : Mask} (ha : a ∈ ([1156,2180,4228,290,1058,2082,8226,322,1090,2114,8258] : List Mask)) :
    ∃ m ∈ ([1156,4228,290,1058,322,1090] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,529,580] : List Mask).map (renameMask f)).Perm [3073,4610,8456,529,580] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4228,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨290,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W3_73_R5A529A580Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,529,580] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1156,2180,4228,290,1058,2082,8226,322,1090,2114,8258]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A529A580Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A580Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A580Suffix4228
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A580Suffix290
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A580Suffix1058
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A580Suffix322
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A580Suffix1090

#print axioms PaschCompletion.p25U3W3_73_R5A529A580Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A529A1156Color {a : Mask} (ha : a ∈ ([1058,1090,386,2178,8322,580,2116,4164] : List Mask)) :
    ∃ m ∈ ([1058,1090,386,2178,8322,580,2116,4164] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,529,1156] : List Mask).map (renameMask f)).Perm [3073,4610,8456,529,1156] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1058,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1090,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨580,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2116,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4164,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_73_R5A529A1156Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,529,1156] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1058,1090,386,2178,8322,580,2116,4164]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A529A1156Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix1058
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix1090
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix386
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix2178
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix8322
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix580
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix2116
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529A1156Suffix4164

#print axioms PaschCompletion.p25U3W3_73_R5A529A1156Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A529Color {a : Mask} (ha : a ∈ ([1034,2058,386,1154,2178,8322,580,1092,2116,4164,644,1156,2180,4228] : List Mask)) :
    ∃ m ∈ ([1034,386,1154,580,1092,4164,644,1156,4228] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,529] : List Mask).map (renameMask f)).Perm [3073,4610,8456,529] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1034,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1154,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1154,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨580,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1092,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4164,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨644,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨4228,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)



















theorem PaschCompletion.p25U3W3_73_R5A529Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,529] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1034,2058,386,1154,2178,8322,580,1092,2116,4164,644,1156,2180,4228]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A529Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_73_R5A529A1034Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R5A529A386Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529Suffix1154
  · exact hNew.p25U3W3_73_R5A529A580Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529Suffix1092
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529Suffix4164
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529Suffix644
  · exact hNew.p25U3W3_73_R5A529A1156Excluded hw' hv' hSub
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A529Suffix4228

#print axioms PaschCompletion.p25U3W3_73_R5A529Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A274Color {a : Mask} (ha : a ∈ ([292,8228,416,8352,1154,2178,8322] : List Mask)) :
    ∃ m ∈ ([292,8228,416,8352,1154,8322] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,274] : List Mask).map (renameMask f)).Perm [3073,4610,8456,274] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨292,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8228,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨416,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8352,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1154,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1154,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨8322,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)













theorem PaschCompletion.p25U3W3_73_R5A274Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,274] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [292,8228,416,8352,1154,2178,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A274Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A274Suffix292
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A274Suffix8228
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A274Suffix416
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A274Suffix8352
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A274Suffix1154
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A274Suffix8322

#print axioms PaschCompletion.p25U3W3_73_R5A274Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5A1042Color {a : Mask} (ha : a ∈ ([1060,2084,1156,2180,1184,2208,386,2178,8322] : List Mask)) :
    ∃ m ∈ ([1060,2084,1156,2180,1184,2208,386,2178] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456,1042] : List Mask).map (renameMask f)).Perm [3073,4610,8456,1042] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1060,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2084,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1156,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2180,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1184,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2208,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨2178,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨386,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,12,10,11,9,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

















theorem PaschCompletion.p25U3W3_73_R5A1042Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456,1042] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [1060,2084,1156,2180,1184,2208,386,2178,8322]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5A1042Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix1060
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix2084
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix1156
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix2180
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix1184
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix2208
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix386
  · exact p25U3W3_73Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R5A1042Suffix2178

#print axioms PaschCompletion.p25U3W3_73_R5A1042Excluded
end ShanDenseSemantics.PJ25U3W3

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)

private theorem p25U3W3_73_R5Color {a : Mask} (ha : a ∈ ([273,529,4113,8209,289,545,4129,8225,274,1042,2066,8210,290,1058,2082,8226] : List Mask)) :
    ∃ m ∈ ([273,529,274,1042] : List Mask), ∃ f : Label → Label,
      Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (([3073,4610,8456] : List Mask).map (renameMask f)).Perm [3073,4610,8456] ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨529,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨529,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨529,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨529,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨273,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨1042,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨274,by decide +kernel,?_⟩
    exact p25U3W3_73Pack [0,1,2,3,5,4,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)









theorem PaschCompletion.p25U3W3_73_R5Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : ([3073,4610,8456] : List Mask) ⊆ E) : False := by
  obtain ⟨a,ha,hBan⟩ := h.p25U3W3_73ForceAfter hv hX (by decide +kernel)
    (B := [273,529,4113,8209,289,545,4129,8225,274,1042,2066,8210,290,1058,2082,8226]) (by decide +kernel)
  obtain ⟨m,hm,hColor⟩ := p25U3W3_73_R5Color hBan
  obtain ⟨H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3_73MoveChoice hw hv hX ha hColor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_73_R5A273Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R5A529Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R5A274Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R5A1042Excluded hw' hv' hSub

#print axioms PaschCompletion.p25U3W3_73_R5Excluded
end ShanDenseSemantics.PJ25U3W3
