import PaschLeftFinal
import PaschU2Cap16Bridge
namespace ShanDenseSemantics
open Pasch25U2W0Audit

theorem bb_u2_A_cap16 {m w v : Nat} {H D E : List Nat}
    (h : BBPhysical m 2 w v H D E) : v ≤ 16 :=
  bb_u2_A_cap16_of_v17 (fun h => OML.PaschLeftTransport.bb_u2_v17_excluded h) h

theorem bb_rest12_of_seven (seven : BBRows bbRestAfterU2Cap16) : BBRows bbRest :=
  bb_rest12_of_seven_of_v17 (fun h => OML.PaschLeftTransport.bb_u2_v17_excluded h) seven

#print axioms bb_u2_A_cap16
#print axioms bb_rest12_of_seven
end ShanDenseSemantics
