import FQPencilPin2Src12
import FQPencilPin2Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src1220 h)
#print axioms noCtx
end FQPencilPin2
