import B51FourMaskRUPSource
import FourFiveRowBridge
import FiveSortedTable

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
def canon : List Nat := [13,22,42,49,67]
def pool : List Nat := [13,22,24,36,42,49,67,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768]
def i := 7
def pins : List Pick := []
open ShanRankNineArithmetic.B51Geometry ShanRankNineArithmetic.B51Geometry.FourSix
theorem actualCovers {rs} (h : AnchorSpec canon rs) : Covers pool rs :=
  fun _r hr _b hb => FourFiveNum.pool_mem_of_valid (five_rowSpec h hr) hb
theorem src0 {rs} (_h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 0 := by intro z hz; omega
end FiveSorted
