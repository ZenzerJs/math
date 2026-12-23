import PaschV17Patterns
import PaschV17Grouped
import PaschV17Rep0Pat0123
import PaschV17Rep0Pat0124
import PaschV17Rep0Pat0125
import PaschV17Rep0Pat0134
import PaschV17Rep0Pat0135
import PaschV17Rep0Pat0145
import PaschV17Rep0Pat0234
import PaschV17Rep0Pat0235
import PaschV17Rep0Pat0245
import PaschV17Rep0Pat0345
import PaschV17Rep0Pat1234
import PaschV17Rep0Pat1235
import PaschV17Rep0Pat1245
import PaschV17Rep0Pat1345
import PaschV17Rep0Pat2345
set_option maxHeartbeats 1000000

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
open ShanDenseSearch
open OpenMathLab.PaschV17RepAudit

theorem rep0_fifteen :
    ∀ I ∈ keptIndices, searchRight (slotsAt I) 4 ([321,386,578,4225] ++ seed) = false :=
  fifteen_intro _ rejects_first_rep_keep0123 rejects_first_rep_keep0124 rejects_first_rep_keep0125 rejects_first_rep_keep0134 rejects_first_rep_keep0135 rejects_first_rep_keep0145 rejects_first_rep_keep0234 rejects_first_rep_keep0235 rejects_first_rep_keep0245 rejects_first_rep_keep0345 rejects_first_rep_keep1234 rejects_first_rep_keep1235 rejects_first_rep_keep1245 rejects_first_rep_keep1345 rejects_first_rep_keep2345

theorem rep0_excluded_mod_perm {H left ts ys : List Mask} (hc : Coherent 4 H)
    (hP : left.Perm [321,386,578,4225])
    (hR : SidePick (RightS0.map Prod.snd) ts) (ht : ts.length = 4)
    (hy : Fill crossSlots ys)
    (hm : ∀ t ∈ paschPartialSeed [] ++ left ++ ts ++ ys, t ∈ H)
    (hn : (paschPartialSeed [] ++ left ++ ts ++ ys).Nodup) : False := by
  exact forbid_exact_left_from_15 hc hP hR ht hy hm hn rep0_fifteen

#print axioms rep0_fifteen
#print axioms rep0_excluded_mod_perm
end ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
