import FQPencilPin4Src14
import FQPencilPin4Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src1450 h)
#print axioms noCtx
end FQPencilPin4
