import PaschV16Finish
import RootV16Rep0Pat0123
import RootV16Rep0Pat0124
import RootV16Rep0Pat0125
import RootV16Rep0Pat0134
import RootV16Rep0Pat0135
import RootV16Rep0Pat0145
import RootV16Rep0Pat0234
import RootV16Rep0Pat0235
import RootV16Rep0Pat0245
import RootV16Rep0Pat0345
import RootV16Rep0Pat1234
import RootV16Rep0Pat1235
import RootV16Rep0Pat1245
import RootV16Rep0Pat1345
import RootV16Rep0Pat2345
import RootV16Rep1Pat0123
import RootV16Rep1Pat0124
import RootV16Rep1Pat0125
import RootV16Rep1Pat0134
import RootV16Rep1Pat0135
import RootV16Rep1Pat0145
import RootV16Rep1Pat0234
import RootV16Rep1Pat0235
import RootV16Rep1Pat0245
import RootV16Rep1Pat0345
import RootV16Rep1Pat1234
import RootV16Rep1Pat1235
import RootV16Rep1Pat1245
import RootV16Rep1Pat1345
import RootV16Rep1Pat2345
import RootV16Rep2Pat0123
import RootV16Rep2Pat0124
import RootV16Rep2Pat0125
import RootV16Rep2Pat0134
import RootV16Rep2Pat0135
import RootV16Rep2Pat0145
import RootV16Rep2Pat0234
import RootV16Rep2Pat0235
import RootV16Rep2Pat0245
import RootV16Rep2Pat0345
import RootV16Rep2Pat1234
import RootV16Rep2Pat1235
import RootV16Rep2Pat1245
import RootV16Rep2Pat1345
import RootV16Rep2Pat2345
import RootV16Rep3Pat0123
import RootV16Rep3Pat0124
import RootV16Rep3Pat0125
import RootV16Rep3Pat0134
import RootV16Rep3Pat0135
import RootV16Rep3Pat0145
import RootV16Rep3Pat0234
import RootV16Rep3Pat0235
import RootV16Rep3Pat0245
import RootV16Rep3Pat0345
import RootV16Rep3Pat1234
import RootV16Rep3Pat1235
import RootV16Rep3Pat1245
import RootV16Rep3Pat1345
import RootV16Rep3Pat2345
import RootV16Rep4Pat0123
import RootV16Rep4Pat0124
import RootV16Rep4Pat0125
import RootV16Rep4Pat0134
import RootV16Rep4Pat0135
import RootV16Rep4Pat0145
import RootV16Rep4Pat0234
import RootV16Rep4Pat0235
import RootV16Rep4Pat0245
import RootV16Rep4Pat0345
import RootV16Rep4Pat1234
import RootV16Rep4Pat1235
import RootV16Rep4Pat1245
import RootV16Rep4Pat1345
import RootV16Rep4Pat2345
set_option maxHeartbeats 3500000
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
open ShanDenseSearch
open Patterns

theorem exactV16Certificate : v16Certificate := by
  intro r hr I hi
  simp only [checkedLeftReps,List.mem_cons,List.not_mem_nil,or_false] at hr
  simp only [keptIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v16_rep0_keep0123
    · exact v16_rep0_keep0124
    · exact v16_rep0_keep0125
    · exact v16_rep0_keep0134
    · exact v16_rep0_keep0135
    · exact v16_rep0_keep0145
    · exact v16_rep0_keep0234
    · exact v16_rep0_keep0235
    · exact v16_rep0_keep0245
    · exact v16_rep0_keep0345
    · exact v16_rep0_keep1234
    · exact v16_rep0_keep1235
    · exact v16_rep0_keep1245
    · exact v16_rep0_keep1345
    · exact v16_rep0_keep2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v16_rep1_keep0123
    · exact v16_rep1_keep0124
    · exact v16_rep1_keep0125
    · exact v16_rep1_keep0134
    · exact v16_rep1_keep0135
    · exact v16_rep1_keep0145
    · exact v16_rep1_keep0234
    · exact v16_rep1_keep0235
    · exact v16_rep1_keep0245
    · exact v16_rep1_keep0345
    · exact v16_rep1_keep1234
    · exact v16_rep1_keep1235
    · exact v16_rep1_keep1245
    · exact v16_rep1_keep1345
    · exact v16_rep1_keep2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v16_rep2_keep0123
    · exact v16_rep2_keep0124
    · exact v16_rep2_keep0125
    · exact v16_rep2_keep0134
    · exact v16_rep2_keep0135
    · exact v16_rep2_keep0145
    · exact v16_rep2_keep0234
    · exact v16_rep2_keep0235
    · exact v16_rep2_keep0245
    · exact v16_rep2_keep0345
    · exact v16_rep2_keep1234
    · exact v16_rep2_keep1235
    · exact v16_rep2_keep1245
    · exact v16_rep2_keep1345
    · exact v16_rep2_keep2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v16_rep3_keep0123
    · exact v16_rep3_keep0124
    · exact v16_rep3_keep0125
    · exact v16_rep3_keep0134
    · exact v16_rep3_keep0135
    · exact v16_rep3_keep0145
    · exact v16_rep3_keep0234
    · exact v16_rep3_keep0235
    · exact v16_rep3_keep0245
    · exact v16_rep3_keep0345
    · exact v16_rep3_keep1234
    · exact v16_rep3_keep1235
    · exact v16_rep3_keep1245
    · exact v16_rep3_keep1345
    · exact v16_rep3_keep2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v16_rep4_keep0123
    · exact v16_rep4_keep0124
    · exact v16_rep4_keep0125
    · exact v16_rep4_keep0134
    · exact v16_rep4_keep0135
    · exact v16_rep4_keep0145
    · exact v16_rep4_keep0234
    · exact v16_rep4_keep0235
    · exact v16_rep4_keep0245
    · exact v16_rep4_keep0345
    · exact v16_rep4_keep1234
    · exact v16_rep4_keep1235
    · exact v16_rep4_keep1245
    · exact v16_rep4_keep1345
    · exact v16_rep4_keep2345

theorem bb_u2_v16_excluded {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 16 H D E) : False :=
  bb_u2_v16_excluded_of_certificate exactV16Certificate h

theorem bb_u2_A_cap15 {m w v : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w v H D E) : v ≤ 15 :=
  bb_u2_A_cap15_of_certificate exactV16Certificate h

theorem bb_rest12_of_five (five : BBRows bbRestAfterU2Cap15) : BBRows bbRest :=
  bb_rest12_of_five_of_certificate exactV16Certificate five

#print axioms exactV16Certificate
#print axioms bb_u2_v16_excluded
#print axioms bb_u2_A_cap15
#print axioms bb_rest12_of_five
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
