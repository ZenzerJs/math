import FQSixCommonPool
import FQSixPin10Table

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
def canon : List Nat := [19,28,37,42,70,73]
def pool : List Nat := [19,28,37,42,48,70,73,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768]
def i := 9
def pins : List Pick := [(0,513),(1,528),(2,640),(3,768)]
theorem actualPool : poolOK canon pool=true := FQSixCommon.actualPool
theorem src0 {rs} (_h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 0 := by intro z hz; omega
end FQSixPin10
