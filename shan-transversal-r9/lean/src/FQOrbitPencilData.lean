import B51FourPartnerOrbit

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def canon : List Nat := [7,25,97,385]
def pool : List Nat := [7,10,12,18,20,25,34,36,40,48,66,68,72,80,97,130,132,136,144,160,192,258,260,264,272,288,320,385,513,514,516,520,528,544,576,640,768]
def reps : List (List Nat) := [[514,520,544,640],[514,516,520,544],[514,516,520,528],[513,514,520,544],[513,514,516,520]]
theorem completePool : poolOK canon pool=true := by decide +kernel

end FQOrbitPencil
