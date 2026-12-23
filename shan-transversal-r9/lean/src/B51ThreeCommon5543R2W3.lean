import B51ThreeCommon5543R2
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
def cn2W_3_0 : List Cn5543Partner := [([257,516,136,80],[([129,34,260,72,528],[18,48,66,68,72,132,144,160,192,258,260,264,272,288,320,384,514,528,576,640,768],[])])]
theorem cn2W_3_0_ok : cn2W_3_0.all (cn5543PartnerOK cn2C)=true := by decide +kernel
def cn2W_3 : List Cn5543Partner := cn2W_3_0
theorem cn2W_3_ok : (fun T=>T.all (cn5543PartnerOK cn2C)) cn2W_3=true := by
  exact cn2W_3_0_ok
end B51ThreeCommon
