import PaschRep0Join
import PaschV17Rep1Numeric
import PaschV17Rep2Numeric
import PaschV17Rep3Numeric
import PaschV17Rep4Numeric
set_option maxHeartbeats 1000000

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
open ShanDenseSearch
open OpenMathLab.PaschV17RepAudit

def checkedLeftReps : List (List Mask) :=
 [[321,386,578,4225],[321,386,578,8260],[321,386,8258,8321],
  [321,386,8258,8324],[321,578,4225,8322]]

theorem checkedReps_fifteen {r : List Mask} (hr : r ∈ checkedLeftReps) :
    ∀ I ∈ keptIndices, searchRight (slotsAt I) 4 (r ++ seed) = false := by
  simp only [checkedLeftReps,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact rep0_fifteen
  · exact fifteen_intro _ rep1_0123 rep1_0124 rep1_0125 rep1_0134 rep1_0135 rep1_0145 rep1_0234 rep1_0235 rep1_0245 rep1_0345 rep1_1234 rep1_1235 rep1_1245 rep1_1345 rep1_2345
  · exact fifteen_intro _ rep2_0123 rep2_0124 rep2_0125 rep2_0134 rep2_0135 rep2_0145 rep2_0234 rep2_0235 rep2_0245 rep2_0345 rep2_1234 rep2_1235 rep2_1245 rep2_1345 rep2_2345
  · exact fifteen_intro _ rep3_0123 rep3_0124 rep3_0125 rep3_0134 rep3_0135 rep3_0145 rep3_0234 rep3_0235 rep3_0245 rep3_0345 rep3_1234 rep3_1235 rep3_1245 rep3_1345 rep3_2345
  · exact fifteen_intro _ rep4_0123 rep4_0124 rep4_0125 rep4_0134 rep4_0135 rep4_0145 rep4_0234 rep4_0235 rep4_0245 rep4_0345 rep4_1234 rep4_1235 rep4_1245 rep4_1345 rep4_2345

theorem checkedReps_excluded_mod_perm {H left r ts ys : List Mask} (hc : Coherent 4 H)
    (hr : r ∈ checkedLeftReps) (hP : left.Perm r)
    (hR : SidePick (RightS0.map Prod.snd) ts) (ht : ts.length = 4)
    (hy : Fill crossSlots ys)
    (hm : ∀ t ∈ paschPartialSeed [] ++ left ++ ts ++ ys, t ∈ H)
    (hn : (paschPartialSeed [] ++ left ++ ts ++ ys).Nodup) : False := by
  exact forbid_exact_left_from_15 hc hP hR ht hy hm hn (checkedReps_fifteen hr)

#print axioms checkedReps_fifteen
#print axioms checkedReps_excluded_mod_perm
end ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
