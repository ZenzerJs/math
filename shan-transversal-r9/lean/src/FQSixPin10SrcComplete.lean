import FQSixPin10Src12
import FQSixPin10Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src795 h)
#print axioms noCtx
end FQSixPin10
