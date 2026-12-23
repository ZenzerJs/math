import B51ThreeCommon5543R0W0
import B51ThreeCommon5543R0W1
import B51ThreeCommon5543R0W2
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn0W : List Cn5543Partner := cn0W_0 ++ cn0W_1 ++ cn0W_2
theorem cn0W_ok : (fun T=>T.all (cn5543PartnerOK cn0C)) cn0W=true := by
  simp only [cn0W,List.all_append,cn0W_0_ok,cn0W_1_ok,cn0W_2_ok,Bool.and_self]
theorem cn0W_eq : cn0W.map Prod.fst=cn0Near := by decide +kernel
end B51ThreeCommon
