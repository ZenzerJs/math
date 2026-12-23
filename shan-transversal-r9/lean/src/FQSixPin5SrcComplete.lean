import FQSixPin5Src9
import FQSixPin5Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src607 h)
#print axioms noCtx
end FQSixPin5
