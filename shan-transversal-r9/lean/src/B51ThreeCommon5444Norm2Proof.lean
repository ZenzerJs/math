import B51ThreeCommon5444Norm2Rows0
import B51ThreeCommon5444Norm2Rows1
import B51ThreeCommon5444Norm2Rows2
import B51ThreeCommon5444Norm2Rows3
import B51ThreeCommon5444Norm2Rows4
import B51ThreeCommon5444Norm2Rows5
import B51ThreeCommon5444Norm2Rows6
import B51ThreeCommon5444Norm2Rows7
import B51ThreeCommon5444Norm2Rows8
import B51ThreeCommon5444Norm2Rows9
import B51ThreeCommon5444Norm2Rows10
import B51ThreeCommon5444Norm2Rows11
import B51ThreeCommon5444Norm2Rows12
import B51ThreeCommon5444Norm2Rows13
import B51ThreeCommon5444Norm2Rows14
import B51ThreeCommon5444Norm2Rows15
import B51ThreeCommon5444Norm2Rows16
import B51ThreeCommon5444Norm2Rows17
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose

def pin2Proof : List PinNearRow := pin2Proof_0 ++ pin2Proof_1 ++ pin2Proof_2 ++ pin2Proof_3 ++ pin2Proof_4 ++ pin2Proof_5 ++ pin2Proof_6 ++ pin2Proof_7 ++ pin2Proof_8 ++ pin2Proof_9 ++ pin2Proof_10 ++ pin2Proof_11 ++ pin2Proof_12 ++ pin2Proof_13 ++ pin2Proof_14 ++ pin2Proof_15 ++ pin2Proof_16 ++ pin2Proof_17
theorem pin2Proof_ok : (fun T=>T.all (pinRowOK pinNearBits pin2A)) pin2Proof=true := by
  simp only [pin2Proof,List.all_append,pin2Proof_0_ok,pin2Proof_1_ok,pin2Proof_2_ok,pin2Proof_3_ok,pin2Proof_4_ok,pin2Proof_5_ok,pin2Proof_6_ok,pin2Proof_7_ok,pin2Proof_8_ok,pin2Proof_9_ok,pin2Proof_10_ok,pin2Proof_11_ok,pin2Proof_12_ok,pin2Proof_13_ok,pin2Proof_14_ok,pin2Proof_15_ok,pin2Proof_16_ok,pin2Proof_17_ok,Bool.and_self]
theorem pin2Proof_eq : pin2Proof.map Prod.fst=pin2BR := by decide +kernel
end B51ThreeCommon
