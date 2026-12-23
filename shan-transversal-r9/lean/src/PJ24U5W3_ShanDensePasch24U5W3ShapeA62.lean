import PJ24U5W3_ShanDensePasch24U5W3Core62

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3073_4609_8456 :
    let old := paschPartialSeed [100,140,193] ++ [3073,4609,8456]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3073_4609_8456
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3073_4609_8464 :
    let old := paschPartialSeed [100,140,193] ++ [3073,4609,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3073_4609_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3073_4616_8456 :
    let old := paschPartialSeed [100,140,193] ++ [3073,4616,8456]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3073_4616_8456
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3073_4616_8480 :
    let old := paschPartialSeed [100,140,193] ++ [3073,4616,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3073_4616_8480
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3073_4624_8464 :
    let old := paschPartialSeed [100,140,193] ++ [3073,4624,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3073_4624_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3080_4616_8464 :
    let old := paschPartialSeed [100,140,193] ++ [3080,4616,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3080_4616_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3080_4616_8480 :
    let old := paschPartialSeed [100,140,193] ++ [3080,4616,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3080_4616_8480
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3A_suffix_3080_4624_8464 :
    let old := paschPartialSeed [100,140,193] ++ [3080,4624,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3A_suffix_3080_4624_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch
open FanoMinus (prefixGrow)

def p24W3AReps : List (List Mask) := [[3073,4609,8456], [3073,4609,8464], [3073,4616,8456], [3073,4616,8480], [3073,4624,8464], [3080,4616,8464], [3080,4616,8480], [3080,4624,8464]]
private def p24W3Afa : List Mask := [8449,8456,8464,8480]
private def p24W3Afb : List Mask := [4609,4616,4624,4640]
private def p24W3Afc : List Mask := [3073,3080,3088,3104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2200000 in
private theorem p24W3ARaw :
    prefixGrow (p24F2Stock [100,140,193]) 3 [] = p24F3RawOwners p24W3Afa p24W3Afb p24W3Afc :=
  by decide +kernel
private def p24W3ATab_8449_4609 : List (Nat × List Label) := [
  (0,[]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[0,1,2,5,4,3,7,6,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8449_4609 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8449 4609) p24W3ATab_8449_4609).all id = true :=
  by decide +kernel
private def p24W3ATab_8449_4616 : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[]),
  (3,[0,1,2,3,4,5,6,7,10,9,8,13,12,11])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8449_4616 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8449 4616) p24W3ATab_8449_4616).all id = true :=
  by decide +kernel
private def p24W3ATab_8449_4624 : List (Nat × List Label) := [
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[]),
  (4,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8449_4624 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8449 4624) p24W3ATab_8449_4624).all id = true :=
  by decide +kernel
private def p24W3ATab_8449_4640 : List (Nat × List Label) := [
  (0,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[]),
  (2,[0,1,2,5,4,3,7,6,10,8,9,12,13,11])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8449_4640 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8449 4640) p24W3ATab_8449_4640).all id = true :=
  by decide +kernel
private def p24W3ATab_8456_4609 : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (0,[]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8456_4609 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8456 4609) p24W3ATab_8456_4609).all id = true :=
  by decide +kernel
private def p24W3ATab_8456_4616 : List (Nat × List Label) := [
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8456_4616 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8456 4616) p24W3ATab_8456_4616).all id = true :=
  by decide +kernel
private def p24W3ATab_8456_4624 : List (Nat × List Label) := [
  (0,[]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8456_4624 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8456 4624) p24W3ATab_8456_4624).all id = true :=
  by decide +kernel
private def p24W3ATab_8456_4640 : List (Nat × List Label) := [
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[]),
  (6,[0,1,2,5,4,3,7,6,8,9,10,11,12,13])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8456_4640 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8456 4640) p24W3ATab_8456_4640).all id = true :=
  by decide +kernel
private def p24W3ATab_8464_4609 : List (Nat × List Label) := [
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[]),
  (4,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8464_4609 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8464 4609) p24W3ATab_8464_4609).all id = true :=
  by decide +kernel
private def p24W3ATab_8464_4616 : List (Nat × List Label) := [
  (0,[]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8464_4616 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8464 4616) p24W3ATab_8464_4616).all id = true :=
  by decide +kernel
private def p24W3ATab_8464_4624 : List (Nat × List Label) := [
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[]),
  (7,[0,1,2,5,4,3,7,6,8,9,10,11,12,13])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8464_4624 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8464 4624) p24W3ATab_8464_4624).all id = true :=
  by decide +kernel
private def p24W3ATab_8464_4640 : List (Nat × List Label) := [
  (0,[]),
  (0,[]),
  (7,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (5,[0,1,2,5,4,3,7,6,8,9,10,11,12,13])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8464_4640 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8464 4640) p24W3ATab_8464_4640).all id = true :=
  by decide +kernel
private def p24W3ATab_8480_4609 : List (Nat × List Label) := [
  (0,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (0,[]),
  (2,[0,1,2,5,4,3,7,6,8,10,9,12,11,13])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8480_4609 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8480 4609) p24W3ATab_8480_4609).all id = true :=
  by decide +kernel
private def p24W3ATab_8480_4616 : List (Nat × List Label) := [
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[]),
  (6,[0,1,2,5,4,3,7,6,9,8,10,11,13,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8480_4616 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8480 4616) p24W3ATab_8480_4616).all id = true :=
  by decide +kernel
private def p24W3ATab_8480_4624 : List (Nat × List Label) := [
  (0,[]),
  (0,[]),
  (7,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (5,[0,1,2,5,4,3,7,6,9,8,10,11,13,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8480_4624 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8480 4624) p24W3ATab_8480_4624).all id = true :=
  by decide +kernel
private def p24W3ATab_8480_4640 : List (Nat × List Label) := [
  (2,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (6,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (5,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3ACell_8480_4640 :
    (p24W3Afc.zipWith (p24F3CellCheck [100,140,193] p24W3AReps 8480 4640) p24W3ATab_8480_4640).all id = true :=
  by decide +kernel

theorem p24W3ATwoOwnerCover {Q : List Mask} (hQ : Q ∈ p24F3Feasible [100,140,193]) :
    ∃ R ∈ p24W3AReps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,140,193]).map (renameMask f)).Perm (paschPartialSeed [100,140,193]) ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (Q.map (renameMask f)).Perm R := by
  obtain ⟨a,ha,b,hb,c,hc,rfl,hKeep⟩ := p24F3_extractTwoOwnerIndex p24W3ARaw hQ
  simp only [p24W3Afa,List.mem_cons,List.not_mem_nil,or_false] at ha
  simp only [p24W3Afb,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8449_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8449_4616 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8449_4624 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8449_4640 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8456_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8456_4616 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8456_4624 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8456_4640 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8464_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8464_4616 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8464_4624 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8464_4640 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8480_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8480_4616 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8480_4624 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3ACell_8480_4640 hc hKeep

theorem PaschCompletion.no24U5W3A {H E : List Mask}
    (h : PaschCompletion H [100,140,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F3_CanonicalByCover hw hv (fun _ hQ => p24W3ATwoOwnerCover hQ)
  simp only [p24W3AReps,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3073_4609_8456
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3073_4609_8464
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3073_4616_8456
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3073_4616_8480
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3073_4624_8464
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3080_4616_8464
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3080_4616_8480
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3A_suffix_3080_4624_8464

#print axioms p24W3ATwoOwnerCover
#print axioms PaschCompletion.no24U5W3A
end ShanDenseSemantics.PJ24U5W3
