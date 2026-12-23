import B51ThreeCommon5543R4W0
import B51ThreeCommon5543R4W1
import B51ThreeCommon5543R4W2
import B51ThreeCommon5543R4W3
import B51ThreeCommon5543R4W4
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn4W : List Cn5543Partner := cn4W_0 ++ cn4W_1 ++ cn4W_2 ++ cn4W_3 ++ cn4W_4
theorem cn4W_ok : (fun T=>T.all (cn5543PartnerOK cn4C)) cn4W=true := by
  simp only [cn4W,List.all_append,cn4W_0_ok,cn4W_1_ok,cn4W_2_ok,cn4W_3_ok,cn4W_4_ok,Bool.and_self]
theorem cn4W_eq : cn4W.map Prod.fst=cn4Near := by decide +kernel
end B51ThreeCommon
