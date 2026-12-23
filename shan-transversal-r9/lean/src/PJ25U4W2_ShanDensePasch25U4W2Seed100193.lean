import PJ25U4W2_ShanDensePasch25U4W2Core

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3100000 in
theorem p25U4W2_100193_suffix_3073_4609 :
    let old := paschPartialSeed [100,193] ++ [3073,4609]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_100193_suffix_3073_4609
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3100000 in
theorem p25U4W2_100193_suffix_3073_4616 :
    let old := paschPartialSeed [100,193] ++ [3073,4616]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_100193_suffix_3073_4616
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3100000 in
theorem p25U4W2_100193_suffix_3080_4616 :
    let old := paschPartialSeed [100,193] ++ [3080,4616]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_100193_suffix_3080_4616
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3100000 in
theorem p25U4W2_100193_suffix_3080_4624 :
    let old := paschPartialSeed [100,193] ++ [3080,4624]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_100193_suffix_3080_4624
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3100000 in
theorem p25U4W2_100193_suffix_3104_4640 :
    let old := paschPartialSeed [100,193] ++ [3104,4640]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_100193_suffix_3104_4640
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p25U4W2_100193_rescue_3073_4640_392 :
    let old := paschPartialSeed [100,193] ++ [3073,4640,392]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W2_100193_rescue_3073_4640_392
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p25U4W2_100193_rescue_3073_4640_522 :
    let old := paschPartialSeed [100,193] ++ [3073,4640,522]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W2_100193_rescue_3073_4640_522
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p25U4W2_100193_rescue_3073_4640_1034 :
    let old := paschPartialSeed [100,193] ++ [3073,4640,1034]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W2_100193_rescue_3073_4640_1034
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p25U4W2_100193_rescue_3080_4640_290 :
    let old := paschPartialSeed [100,193] ++ [3080,4640,290]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W2_100193_rescue_3080_4640_290
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem p25U4W2_100193_rescue_3080_4640_1058 :
    let old := paschPartialSeed [100,193] ++ [3080,4640,1058]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W2_100193_rescue_3080_4640_1058
end ShanDenseSemantics.PJ25U4W2
namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch
open FanoMinus (all_from_35_chunks rowPerm rowPerm_bijection)
def p25U4W2_100193Reps : List (List Mask) := [[3073,4609], [3073,4616], [3073,4640], [3080,4616], [3080,4624], [3080,4640], [3104,4640]]
def p25U4W2_100193Tab : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,4,3,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,4,3,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,4,3,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,4,3,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (5,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,4,3,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,4,3,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12])
]
def p25U4W2_100193Bits : List Bool :=
  (p24F2Prefixes [100,193]).zipWith (p24F2SymCheck [100,193] p25U4W2_100193Reps) p25U4W2_100193Tab
theorem p25U4W2_100193PrefixCount : (p24F2Prefixes [100,193]).length = 48 := by decide +kernel
theorem p25U4W2_100193Len : (p24F2Prefixes [100,193]).length = p25U4W2_100193Tab.length := by decide +kernel
private theorem p25U4W2_100193Size : p25U4W2_100193Bits.length ≤ 35*2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem p25U4W2_100193Chunk0 : (p25U4W2_100193Bits.take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem p25U4W2_100193Chunk1 : ((p25U4W2_100193Bits.drop 35).take 35).all id = true := by decide +kernel
theorem p25U4W2_100193Checked : p25U4W2_100193Bits.all id = true := by
  apply all_from_35_chunks p25U4W2_100193Bits 2 p25U4W2_100193Size
  intro j hj
  have he : j=0 ∨ j=1 := by omega
  rcases he with rfl | rfl
  · exact p25U4W2_100193Chunk0
  · exact p25U4W2_100193Chunk1


private def p25U4W2_100193Hard : List (List Mask) := [[3073,4640],[3080,4640]]
private def p25U4W2_100193Ban (X : List Mask) : List Mask :=
  if X=[3073,4640] then [266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210]
  else [290,1058,2082,8226,416,1184,2208,8352]
private def p25U4W2_100193AReps (X : List Mask) : List Mask :=
  if X=[3073,4640] then [392,522,1034] else [290,1058]

private def p25U4W2_100193Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [100,193] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,193] X))))

private theorem p25U4W2_100193TwoSlotCap {X : List Mask} (hQ : X ∈ p25U4W2_100193Hard) :
    sCount ((p25U4W2_100193Stock X).map (fun (k,o) => (k,o.filter fun t => !(p25U4W2_100193Ban X).contains t)))
      false (fun _ => true) = 14 := by
  simp only [p25U4W2_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl <;> decide +kernel

/-- Since fifteen A choices are needed, two distinct live A slots
    cannot both be omitted. This does not predict the omitted slot. -/
private theorem p25U4W2_100193TwoSlots {H E X : List Mask} (h : PaschCompletion H [100,193] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : X ⊆ E) (hx : X.Nodup) (hQ : X ∈ p25U4W2_100193Hard)
    (hX0 : X.countP (fun t => hasTwoOn paschF t == false) = 0) :
    ∃ a ∈ E, a ∈ p25U4W2_100193Ban X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,193] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,193])).trans hp
  have hN := hP.symm.nodup hn
  obtain ⟨_,hYN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hYN
    (fun t ht => hP.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hP.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin
    (fun t ht pp => List.mem_append_left _ (hA t ht pp))
    (fun t ht pp => List.mem_append_left _ (hF t ht pp))
  have hPH := (hPerm.append_left (p24U5Old [100,193] X)).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,193] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p25U4W2_100193Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [100,193] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hX0,hv] at hCt
  have hY15 : Y.countP (fun t => hasTwoOn paschF t == false) = 15 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p25U4W2_100193Ban X
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p25U4W2_100193Ban X).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p25U4W2_100193Ban X := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p25U4W2_100193Ban X).contains t) hClean)
      false (fun _ => true)
    rw [p25U4W2_100193TwoSlotCap hQ,hCounts false,hY15] at hCount
    omega



private theorem p25U4W2_100193Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [100,193]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [100,193]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,193]).map (renameMask f)).Perm (paschPartialSeed [100,193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩

private theorem p25U4W2_100193ColorCover {X : List Mask} {a : Mask}
    (hQ : X ∈ p25U4W2_100193Hard) (ha : a ∈ p25U4W2_100193Ban X) :
    ∃ t ∈ p25U4W2_100193AReps X, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,193]).map (renameMask f)).Perm (paschPartialSeed [100,193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = t := by
  simp only [p25U4W2_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl
  · change a ∈ ([266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨392,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨522,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨522,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨392,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,3,4,5,2,1,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨392,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,4,3,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨522,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,4,3,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨522,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,4,3,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨392,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,4,3,5,2,1,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([290,1058,2082,8226,416,1184,2208,8352] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨290,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1058,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1058,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨290,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨290,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1058,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1058,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨290,by decide +kernel,?_⟩
      exact p25U4W2_100193Pack [0,7,6,3,4,5,2,1,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


private theorem p25U4W2_100193Finish {H E R : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hBad : quickRun 4 (p24U5Old [100,193] R) (slotFamily (p24U5Old [100,193] R) paschA paschF)
      0 (15 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)

private theorem p25U4W2_100193FinishPair {H E X : List Mask} {a : Mask}
    (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hSub : (X ++ [a]) ⊆ E) (hQ : X ∈ p25U4W2_100193Hard)
    (hA : a ∈ p25U4W2_100193AReps X) : False := by
  simp only [p25U4W2_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl
  · change a ∈ ([392,522,1034] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl|rfl
    · exact p25U4W2_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W2_100193_rescue_3073_4640_392
    · exact p25U4W2_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W2_100193_rescue_3073_4640_522
    · exact p25U4W2_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W2_100193_rescue_3073_4640_1034
  · change a ∈ ([290,1058] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p25U4W2_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W2_100193_rescue_3080_4640_290
    · exact p25U4W2_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W2_100193_rescue_3080_4640_1058

private theorem p25U4W2_100193KillHard {H E X : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : X ⊆ E) (hQ : X ∈ p25U4W2_100193Hard) : False := by
  have hx : X.Nodup := by
    simp only [p25U4W2_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl <;> decide +kernel
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    simp only [p25U4W2_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl <;> decide +kernel
  obtain ⟨a,ha,hBan⟩ := p25U4W2_100193TwoSlots h hv hX hx hQ h0
  obtain ⟨m,hm,f,hi,hs,hSeed,hMap,side,hFA⟩ := p25U4W2_100193ColorCover hQ hBan
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [100,193] E' :=
    h.renameSeed hi hs hSeed side
  have hc (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side]
  have hSub : (X ++ [m]) ⊆ E' := by
    intro t ht
    rcases List.mem_append.mp ht with hIn | hLast
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr hIn)
      exact List.mem_map.mpr ⟨z,hX hz,rfl⟩
    · have ht' : t = m := List.mem_singleton.mp hLast
      subst t
      exact List.mem_map.mpr ⟨a,ha,hFA⟩
  exact p25U4W2_100193FinishPair hNew ((hc true).trans hw) ((hc false).trans hv) hSub hQ hm

theorem PaschCompletion.no25U4W2Seed100193 {H E : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F2_CanonicalActual hw hv p25U4W2_100193Len p25U4W2_100193Checked
  simp only [p25U4W2_100193Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U4W2_100193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p25U4W2_100193_suffix_3073_4609
  · exact p25U4W2_100193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p25U4W2_100193_suffix_3073_4616
  · exact p25U4W2_100193KillHard hNew hw' hv' hSub (by decide +kernel)
  · exact p25U4W2_100193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p25U4W2_100193_suffix_3080_4616
  · exact p25U4W2_100193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p25U4W2_100193_suffix_3080_4624
  · exact p25U4W2_100193KillHard hNew hw' hv' hSub (by decide +kernel)
  · exact p25U4W2_100193Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p25U4W2_100193_suffix_3104_4640

#print axioms p25U4W2_100193Checked
#print axioms p25U4W2_100193TwoSlots
#print axioms p25U4W2_100193ColorCover
#print axioms PaschCompletion.no25U4W2Seed100193
end ShanDenseSemantics.PJ25U4W2
