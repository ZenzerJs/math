import FQSixPin12Src11
import FQSixPin12Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin12
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src717 h)
#print axioms noCtx
end FQSixPin12
