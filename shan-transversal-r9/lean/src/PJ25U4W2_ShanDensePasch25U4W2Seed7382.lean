import PJ25U4W2_ShanDensePasch25U4W2Core

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3073_4610 :
    let old := paschPartialSeed [73,82] ++ [3073,4610]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3073_4610
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3073_4624 :
    let old := paschPartialSeed [73,82] ++ [3073,4624]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3073_4624
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3073_4609 :
    let old := paschPartialSeed [73,82] ++ [3073,4609]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3073_4609
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3073_4612 :
    let old := paschPartialSeed [73,82] ++ [3073,4612]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3073_4612
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3073_4616 :
    let old := paschPartialSeed [73,82] ++ [3073,4616]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3073_4616
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3073_4640 :
    let old := paschPartialSeed [73,82] ++ [3073,4640]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3073_4640
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3076_4612 :
    let old := paschPartialSeed [73,82] ++ [3076,4612]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3076_4612
end ShanDenseSemantics.PJ25U4W2

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch (quickRun slotFamily)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p25U4W2_7382_suffix_3076_4640 :
    let old := paschPartialSeed [73,82] ++ [3076,4640]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel
#print axioms p25U4W2_7382_suffix_3076_4640
end ShanDenseSemantics.PJ25U4W2
namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch
open FanoMinus (all_from_35_chunks rowPerm rowPerm_bijection)
def p25U4W2_7382Reps : List (List Mask) := [[3073,4609], [3073,4610], [3073,4612], [3073,4616], [3073,4624], [3073,4640], [3076,4612], [3076,4640]]
def p25U4W2_7382Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (4,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (3,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (5,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (5,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (5,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (0,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (2,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (5,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (1,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (0,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (2,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (2,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (6,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (4,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (5,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (4,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (3,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (5,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (2,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (4,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (3,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (5,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (5,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (5,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (5,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (0,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (1,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (2,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (5,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (0,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (2,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (5,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (1,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (0,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (2,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (5,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (1,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (0,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (2,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (2,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (6,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (2,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (6,[3,4,5,0,1,2,6,7,9,10,8,13,11,12])
]
def p25U4W2_7382Bits : List Bool :=
  (p24F2Prefixes [73,82]).zipWith (p24F2SymCheck [73,82] p25U4W2_7382Reps) p25U4W2_7382Witness
theorem p25U4W2_7382PrefixCount : (p24F2Prefixes [73,82]).length = 108 := by decide +kernel
theorem p25U4W2_7382Len : (p24F2Prefixes [73,82]).length = p25U4W2_7382Witness.length := by decide +kernel
private theorem p25U4W2_7382Bound : p25U4W2_7382Bits.length ≤ 35*4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_7382Chunk0 : ((p25U4W2_7382Bits.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_7382Chunk1 : ((p25U4W2_7382Bits.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_7382Chunk2 : ((p25U4W2_7382Bits.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_7382Chunk3 : ((p25U4W2_7382Bits.drop (35*3)).take 35).all id = true := by decide +kernel
theorem p25U4W2_7382Checked : p25U4W2_7382Bits.all id = true := by
  apply all_from_35_chunks p25U4W2_7382Bits 4 p25U4W2_7382Bound
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact p25U4W2_7382Chunk0
  · exact p25U4W2_7382Chunk1
  · exact p25U4W2_7382Chunk2
  · exact p25U4W2_7382Chunk3

#print axioms p25U4W2_7382PrefixCount
#print axioms p25U4W2_7382Checked

theorem PaschCompletion.no25U4W2Seed7382 {H E : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F2_CanonicalActual hw hv p25U4W2_7382Len p25U4W2_7382Checked
  simp only [p25U4W2_7382Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have finish {Q : List Mask} (hQ : Q ⊆ E') (hN : Q.Nodup)
      (hT : Q.countP (fun t => hasTwoOn paschF t == true) = 2)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (bad : quickRun 4 (p24U5Old [73,82] Q) (slotFamily (p24U5Old [73,82] Q) paschA paschF) 0 15 = false) : False := by
    have hr := (hNew.p24U5_prefix hN hQ).1
    rw [hw',hv',hT,hA] at hr
    exact Bool.noConfusion (hr.symm.trans bad)
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3073_4609
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3073_4610
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3073_4612
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3073_4616
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3073_4624
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3073_4640
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3076_4612
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_7382_suffix_3076_4640

#print axioms PaschCompletion.no25U4W2Seed7382
end ShanDenseSemantics.PJ25U4W2
