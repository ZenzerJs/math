import B51ThreeCommon5543R5W0
import B51ThreeCommon5543R5W1
import B51ThreeCommon5543R5W2
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn5W : List Cn5543Partner := cn5W_0 ++ cn5W_1 ++ cn5W_2
theorem cn5W_ok : (fun T=>T.all (cn5543PartnerOK cn5C)) cn5W=true := by
  simp only [cn5W,List.all_append,cn5W_0_ok,cn5W_1_ok,cn5W_2_ok,Bool.and_self]
theorem cn5W_eq : cn5W.map Prod.fst=cn5Near := by decide +kernel
end B51ThreeCommon
