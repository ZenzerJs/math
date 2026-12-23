import FQSixPin8Src7
import FQSixPin8Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin8
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src478 h)
#print axioms noCtx
end FQSixPin8
