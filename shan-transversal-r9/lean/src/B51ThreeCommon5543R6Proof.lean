import B51ThreeCommon5543R6W0
import B51ThreeCommon5543R6W1
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn6W : List Cn5543Partner := cn6W_0 ++ cn6W_1
theorem cn6W_ok : (fun T=>T.all (cn5543PartnerOK cn6C)) cn6W=true := by
  simp only [cn6W,List.all_append,cn6W_0_ok,cn6W_1_ok,Bool.and_self]
theorem cn6W_eq : cn6W.map Prod.fst=cn6Near := by decide +kernel
end B51ThreeCommon
