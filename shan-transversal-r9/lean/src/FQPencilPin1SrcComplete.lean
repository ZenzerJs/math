import FQPencilPin1Src11
import FQPencilPin1Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src1166 h)
#print axioms noCtx
end FQPencilPin1
