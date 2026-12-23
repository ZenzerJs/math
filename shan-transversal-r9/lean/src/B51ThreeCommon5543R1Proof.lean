import B51ThreeCommon5543R1W0
import B51ThreeCommon5543R1W1
import B51ThreeCommon5543R1W2
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn1W : List Cn5543Partner := cn1W_0 ++ cn1W_1 ++ cn1W_2
theorem cn1W_ok : (fun T=>T.all (cn5543PartnerOK cn1C)) cn1W=true := by
  simp only [cn1W,List.all_append,cn1W_0_ok,cn1W_1_ok,cn1W_2_ok,Bool.and_self]
theorem cn1W_eq : cn1W.map Prod.fst=cn1Near := by decide +kernel
end B51ThreeCommon
