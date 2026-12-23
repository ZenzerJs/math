import FQSixPin1Src7
import FQSixPin1Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src466 h)
#print axioms noCtx
end FQSixPin1
