import B51ThreeCommon5543R2W0
import B51ThreeCommon5543R2W1
import B51ThreeCommon5543R2W2
import B51ThreeCommon5543R2W3
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn2W : List Cn5543Partner := cn2W_0 ++ cn2W_1 ++ cn2W_2 ++ cn2W_3
theorem cn2W_ok : (fun T=>T.all (cn5543PartnerOK cn2C)) cn2W=true := by
  simp only [cn2W,List.all_append,cn2W_0_ok,cn2W_1_ok,cn2W_2_ok,cn2W_3_ok,Bool.and_self]
theorem cn2W_eq : cn2W.map Prod.fst=cn2Near := by decide +kernel
end B51ThreeCommon
