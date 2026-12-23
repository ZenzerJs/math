import B51ThreeCommon5543R3W0
import B51ThreeCommon5543R3W1
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn3W : List Cn5543Partner := cn3W_0 ++ cn3W_1
theorem cn3W_ok : (fun T=>T.all (cn5543PartnerOK cn3C)) cn3W=true := by
  simp only [cn3W,List.all_append,cn3W_0_ok,cn3W_1_ok,Bool.and_self]
theorem cn3W_eq : cn3W.map Prod.fst=cn3Near := by decide +kernel
end B51ThreeCommon
