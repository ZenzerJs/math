import PaschV15Conditional
import V15Rep0Pat0123
import V15Rep0Pat0124
import V15Rep0Pat0125
import V15Rep0Pat0134
import V15Rep0Pat0135
import V15Rep0Pat0145
import V15Rep0Pat0234
import V15Rep0Pat0235
import V15Rep0Pat0245
import V15Rep0Pat0345
import V15Rep0Pat1234
import V15Rep0Pat1235
import V15Rep0Pat1245
import V15Rep0Pat1345
import V15Rep0Pat2345
import V15Rep1Pat0123
import V15Rep1Pat0124
import V15Rep1Pat0125
import V15Rep1Pat0134
import V15Rep1Pat0135
import V15Rep1Pat0145
import V15Rep1Pat0234
import V15Rep1Pat0235
import V15Rep1Pat0245
import V15Rep1Pat0345
import V15Rep1Pat1234
import V15Rep1Pat1235
import V15Rep1Pat1245
import V15Rep1Pat1345
import V15Rep1Pat2345
import V15Rep2Pat0123
import V15Rep2Pat0124
import V15Rep2Pat0125
import V15Rep2Pat0134
import V15Rep2Pat0135
import V15Rep2Pat0145
import V15Rep2Pat0234
import V15Rep2Pat0235
import V15Rep2Pat0245
import V15Rep2Pat0345
import V15Rep2Pat1234
import V15Rep2Pat1235
import V15Rep2Pat1245
import V15Rep2Pat1345
import V15Rep2Pat2345
import V15Rep3Pat0123
import V15Rep3Pat0124
import V15Rep3Pat0125
import V15Rep3Pat0134
import V15Rep3Pat0135
import V15Rep3Pat0145
import V15Rep3Pat0234
import V15Rep3Pat0235
import V15Rep3Pat0245
import V15Rep3Pat0345
import V15Rep3Pat1234
import V15Rep3Pat1235
import V15Rep3Pat1245
import V15Rep3Pat1345
import V15Rep3Pat2345
import V15Rep4Pat0123
import V15Rep4Pat0124
import V15Rep4Pat0125
import V15Rep4Pat0134
import V15Rep4Pat0135
import V15Rep4Pat0145
import V15Rep4Pat0234
import V15Rep4Pat0235
import V15Rep4Pat0245
import V15Rep4Pat0345
import V15Rep4Pat1234
import V15Rep4Pat1235
import V15Rep4Pat1245
import V15Rep4Pat1345
import V15Rep4Pat2345
set_option maxHeartbeats 3500000
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open ShanDenseSearch
open Patterns

theorem exactV15Certificate : v15Certificate := by
  intro r hr I hi
  simp only [checkedLeftReps,List.mem_cons,List.not_mem_nil,or_false] at hr
  simp only [keptIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v15_0_0123
    · exact v15_0_0124
    · exact v15_0_0125
    · exact v15_0_0134
    · exact v15_0_0135
    · exact v15_0_0145
    · exact v15_0_0234
    · exact v15_0_0235
    · exact v15_0_0245
    · exact v15_0_0345
    · exact v15_0_1234
    · exact v15_0_1235
    · exact v15_0_1245
    · exact v15_0_1345
    · exact v15_0_2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v15_1_0123
    · exact v15_1_0124
    · exact v15_1_0125
    · exact v15_1_0134
    · exact v15_1_0135
    · exact v15_1_0145
    · exact v15_1_0234
    · exact v15_1_0235
    · exact v15_1_0245
    · exact v15_1_0345
    · exact v15_1_1234
    · exact v15_1_1235
    · exact v15_1_1245
    · exact v15_1_1345
    · exact v15_1_2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v15_2_0123
    · exact v15_2_0124
    · exact v15_2_0125
    · exact v15_2_0134
    · exact v15_2_0135
    · exact v15_2_0145
    · exact v15_2_0234
    · exact v15_2_0235
    · exact v15_2_0245
    · exact v15_2_0345
    · exact v15_2_1234
    · exact v15_2_1235
    · exact v15_2_1245
    · exact v15_2_1345
    · exact v15_2_2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v15_3_0123
    · exact v15_3_0124
    · exact v15_3_0125
    · exact v15_3_0134
    · exact v15_3_0135
    · exact v15_3_0145
    · exact v15_3_0234
    · exact v15_3_0235
    · exact v15_3_0245
    · exact v15_3_0345
    · exact v15_3_1234
    · exact v15_3_1235
    · exact v15_3_1245
    · exact v15_3_1345
    · exact v15_3_2345
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v15_4_0123
    · exact v15_4_0124
    · exact v15_4_0125
    · exact v15_4_0134
    · exact v15_4_0135
    · exact v15_4_0145
    · exact v15_4_0234
    · exact v15_4_0235
    · exact v15_4_0245
    · exact v15_4_0345
    · exact v15_4_1234
    · exact v15_4_1235
    · exact v15_4_1245
    · exact v15_4_1345
    · exact v15_4_2345

theorem bb_u2_w3_v15_excluded {m : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 3 15 H D E) : False :=
  bb_u2_w3_v15_excluded_of_certificate exactV15Certificate h

#print axioms exactV15Certificate
#print axioms bb_u2_w3_v15_excluded
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
