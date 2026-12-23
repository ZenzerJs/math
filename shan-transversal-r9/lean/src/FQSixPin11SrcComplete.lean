import FQSixPin11Src7
import FQSixPin11Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin11
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src456 h)
#print axioms noCtx
end FQSixPin11
