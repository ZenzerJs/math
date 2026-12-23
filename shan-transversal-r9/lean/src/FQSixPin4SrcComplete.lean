import FQSixPin4Src10
import FQSixPin4Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src671 h)
#print axioms noCtx
end FQSixPin4
