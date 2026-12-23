import PaschRowsRestJoin
import PaschV15Certified
import PaschV16Certified
import PaschU3W3V14
import PaschW1V16
import PaschW2V15
import PaschW2V16
namespace ShanDenseSemantics.PaschRowsRestJoin
open Pasch25U2W0Audit.Next
theorem rest_all : BBRows bbRest :=
  assemble V16.bb_u2_A_cap15 V15.bb_u2_w3_v15_excluded
    PaschW1V16.bb_w1_v16_excluded PaschW2V15.bb_w2_v15_excluded
    PaschU3W3V14.bb_u3_w3_v14_excluded PaschW2V16.bb_w2_v16_excluded
#print axioms rest_all
end ShanDenseSemantics.PaschRowsRestJoin
