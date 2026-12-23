import FQSixPin2Src11
import FQSixPin2Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src762 h)
#print axioms noCtx
end FQSixPin2
