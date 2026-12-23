import B51ThreeCommon5444Norm0Rows0
import B51ThreeCommon5444Norm0Rows1
import B51ThreeCommon5444Norm0Rows2
import B51ThreeCommon5444Norm0Rows3
import B51ThreeCommon5444Norm0Rows4
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose

def pin0Proof : List PinNearRow := pin0Proof_0 ++ pin0Proof_1 ++ pin0Proof_2 ++ pin0Proof_3 ++ pin0Proof_4
theorem pin0Proof_ok : (fun T=>T.all (pinRowOK pinNearBits pin0A)) pin0Proof=true := by
  simp only [pin0Proof,List.all_append,pin0Proof_0_ok,pin0Proof_1_ok,pin0Proof_2_ok,pin0Proof_3_ok,pin0Proof_4_ok,Bool.and_self]
theorem pin0Proof_eq : pin0Proof.map Prod.fst=pin0BR := by decide +kernel
end B51ThreeCommon
