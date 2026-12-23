import PJ24U5W3_ShanDensePasch24U5W3Core62

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3073_4609_8450 :
    let old := paschPartialSeed [100,140,208] ++ [3073,4609,8450]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3073_4609_8450
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3073_4609_8452 :
    let old := paschPartialSeed [100,140,208] ++ [3073,4609,8452]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3073_4609_8452
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3073_4609_8464 :
    let old := paschPartialSeed [100,140,208] ++ [3073,4609,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3073_4609_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3073_4612_8452 :
    let old := paschPartialSeed [100,140,208] ++ [3073,4612,8452]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3073_4612_8452
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3073_4612_8464 :
    let old := paschPartialSeed [100,140,208] ++ [3073,4612,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3073_4612_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3073_4624_8464 :
    let old := paschPartialSeed [100,140,208] ++ [3073,4624,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3073_4624_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3076_4612_8452 :
    let old := paschPartialSeed [100,140,208] ++ [3076,4612,8452]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3076_4612_8452
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3076_4612_8464 :
    let old := paschPartialSeed [100,140,208] ++ [3076,4612,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3076_4612_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24W3B_suffix_3076_4624_8464 :
    let old := paschPartialSeed [100,140,208] ++ [3076,4624,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 12 = false := by decide +kernel
#print axioms p24W3B_suffix_3076_4624_8464
end ShanDenseSemantics.PJ24U5W3

namespace ShanDenseSemantics.PJ24U5W3
open ShanDenseSearch
open FanoMinus (prefixGrow)

def p24W3BReps : List (List Mask) := [[3073,4609,8450], [3073,4609,8452], [3073,4609,8464], [3073,4612,8452], [3073,4612,8464], [3073,4624,8464], [3076,4612,8452], [3076,4612,8464], [3076,4624,8464]]
private def p24W3Bfa : List Mask := [8449,8450,8452,8464]
private def p24W3Bfb : List Mask := [4609,4610,4612,4624]
private def p24W3Bfc : List Mask := [3073,3074,3076,3088]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2200000 in
private theorem p24W3BRaw :
    prefixGrow (p24F2Stock [100,140,208]) 3 [] = p24F3RawOwners p24W3Bfa p24W3Bfb p24W3Bfc :=
  by decide +kernel
private def p24W3BTab_8449_4609 : List (Nat × List Label) := [
  (0,[]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8449_4609 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8449 4609) p24W3BTab_8449_4609).all id = true :=
  by decide +kernel
private def p24W3BTab_8449_4610 : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8449_4610 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8449 4610) p24W3BTab_8449_4610).all id = true :=
  by decide +kernel
private def p24W3BTab_8449_4612 : List (Nat × List Label) := [
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,10,9,8,13,12,11])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8449_4612 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8449 4612) p24W3BTab_8449_4612).all id = true :=
  by decide +kernel
private def p24W3BTab_8449_4624 : List (Nat × List Label) := [
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[]),
  (4,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,3,4,5,6,7,10,8,9,12,13,11])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8449_4624 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8449 4624) p24W3BTab_8449_4624).all id = true :=
  by decide +kernel
private def p24W3BTab_8450_4609 : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8450_4609 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8450 4609) p24W3BTab_8450_4609).all id = true :=
  by decide +kernel
private def p24W3BTab_8450_4610 : List (Nat × List Label) := [
  (0,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[]),
  (1,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[1,0,2,3,4,5,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8450_4610 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8450 4610) p24W3BTab_8450_4610).all id = true :=
  by decide +kernel
private def p24W3BTab_8450_4612 : List (Nat × List Label) := [
  (0,[]),
  (1,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (4,[1,0,2,3,4,5,6,7,10,9,8,13,12,11])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8450_4612 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8450 4612) p24W3BTab_8450_4612).all id = true :=
  by decide +kernel
private def p24W3BTab_8450_4624 : List (Nat × List Label) := [
  (0,[]),
  (2,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (5,[1,0,2,3,4,5,6,7,10,8,9,12,13,11])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8450_4624 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8450 4624) p24W3BTab_8450_4624).all id = true :=
  by decide +kernel
private def p24W3BTab_8452_4609 : List (Nat × List Label) := [
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8452_4609 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8452 4609) p24W3BTab_8452_4609).all id = true :=
  by decide +kernel
private def p24W3BTab_8452_4610 : List (Nat × List Label) := [
  (0,[]),
  (1,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[1,0,2,3,4,5,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8452_4610 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8452 4610) p24W3BTab_8452_4610).all id = true :=
  by decide +kernel
private def p24W3BTab_8452_4612 : List (Nat × List Label) := [
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,9,10,8,13,11,12])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8452_4612 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8452 4612) p24W3BTab_8452_4612).all id = true :=
  by decide +kernel
private def p24W3BTab_8452_4624 : List (Nat × List Label) := [
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (8,[0,1,2,3,4,5,6,7,10,8,9,12,13,11])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8452_4624 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8452 4624) p24W3BTab_8452_4624).all id = true :=
  by decide +kernel
private def p24W3BTab_8464_4609 : List (Nat × List Label) := [
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[]),
  (4,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,8,10,9,12,11,13])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8464_4609 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8464 4609) p24W3BTab_8464_4609).all id = true :=
  by decide +kernel
private def p24W3BTab_8464_4610 : List (Nat × List Label) := [
  (0,[]),
  (2,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[1,0,2,3,4,5,6,7,8,10,9,12,11,13])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8464_4610 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8464 4610) p24W3BTab_8464_4610).all id = true :=
  by decide +kernel
private def p24W3BTab_8464_4612 : List (Nat × List Label) := [
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,3,4,5,6,7,8,10,9,12,11,13])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8464_4612 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8464 4612) p24W3BTab_8464_4612).all id = true :=
  by decide +kernel
private def p24W3BTab_8464_4624 : List (Nat × List Label) := [
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[])
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2100000 in
private theorem p24W3BCell_8464_4624 :
    (p24W3Bfc.zipWith (p24F3CellCheck [100,140,208] p24W3BReps 8464 4624) p24W3BTab_8464_4624).all id = true :=
  by decide +kernel

theorem p24W3BTwoOwnerCover {Q : List Mask} (hQ : Q ∈ p24F3Feasible [100,140,208]) :
    ∃ R ∈ p24W3BReps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,140,208]).map (renameMask f)).Perm (paschPartialSeed [100,140,208]) ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ (Q.map (renameMask f)).Perm R := by
  obtain ⟨a,ha,b,hb,c,hc,rfl,hKeep⟩ := p24F3_extractTwoOwnerIndex p24W3BRaw hQ
  simp only [p24W3Bfa,List.mem_cons,List.not_mem_nil,or_false] at ha
  simp only [p24W3Bfb,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8449_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8449_4610 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8449_4612 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8449_4624 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8450_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8450_4610 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8450_4612 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8450_4624 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8452_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8452_4610 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8452_4612 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8452_4624 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8464_4609 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8464_4610 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8464_4612 hc hKeep
  · exact p24F3LookupTwoOwner (by decide +kernel) p24W3BCell_8464_4624 hc hKeep

theorem PaschCompletion.no24U5W3B {H E : List Mask}
    (h : PaschCompletion H [100,140,208] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F3_CanonicalByCover hw hv (fun _ hQ => p24W3BTwoOwnerCover hQ)
  simp only [p24W3BReps,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3073_4609_8450
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3073_4609_8452
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3073_4609_8464
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3073_4612_8452
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3073_4612_8464
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3073_4624_8464
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3076_4612_8452
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3076_4612_8464
  · exact p24W3Finish hNew hSub hw' hv' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p24W3B_suffix_3076_4624_8464

#print axioms p24W3BTwoOwnerCover
#print axioms PaschCompletion.no24U5W3B
end ShanDenseSemantics.PJ24U5W3
