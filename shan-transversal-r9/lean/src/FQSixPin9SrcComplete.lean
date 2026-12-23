import FQSixPin9Src10
import FQSixPin9Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin9
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src700 h)
#print axioms noCtx
end FQSixPin9
