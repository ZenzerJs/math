import B51FourPartnerOrbit

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitOne
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def canon : List Nat := [14,19,37,73]
def pool : List Nat := [14,19,20,24,34,37,40,48,66,68,73,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768]
def reps : List (List Nat) := [[513,514,516,520],[513,514,516,528],[513,514,516,576],[513,514,516,640],[513,514,528,544],[513,514,528,640],[513,514,544,576],[513,514,544,640],[513,514,640,768],[513,528,544,576],[513,528,544,640],[513,528,640,768],[514,516,520,528],[514,516,520,640],[514,516,528,544],[514,516,528,576],[514,516,528,640],[514,516,576,640],[514,516,640,768],[514,528,544,576],[514,528,544,640],[514,528,640,768],[514,544,576,640],[514,544,640,768],[528,544,576,640],[528,544,640,768]]
theorem completePool : poolOK canon pool=true := by decide +kernel

end FQOrbitOne
