import B51ThreeCommon5444Norm1Rows0
import B51ThreeCommon5444Norm1Rows1
import B51ThreeCommon5444Norm1Rows2
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose

def pin1Proof : List PinNearRow := pin1Proof_0 ++ pin1Proof_1 ++ pin1Proof_2
theorem pin1Proof_ok : (fun T=>T.all (pinRowOK pinNearBits pin1A)) pin1Proof=true := by
  simp only [pin1Proof,List.all_append,pin1Proof_0_ok,pin1Proof_1_ok,pin1Proof_2_ok,Bool.and_self]
theorem pin1Proof_eq : pin1Proof.map Prod.fst=pin1BR := by decide +kernel
end B51ThreeCommon
