import B51FourPartnerOrbit

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPasch
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def canon : List Nat := [7,25,42,52]
def pool : List Nat := [7,12,18,25,33,42,52,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768]
def reps : List (List Nat) := [[513,514,516,520],[513,514,516,576],[513,514,520,576],[513,514,528,544],[513,514,528,576],[513,514,576,640],[513,544,576,640],[513,576,640,768]]
theorem completePool : poolOK canon pool=true := by decide +kernel

end FQOrbitPasch
