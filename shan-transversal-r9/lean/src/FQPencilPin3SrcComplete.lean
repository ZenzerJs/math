import FQPencilPin3Src13
import FQPencilPin3Complete

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
theorem noCtx {rs} (h : Ctx canon pool i pins rs) : False := noModel (src1356 h)
#print axioms noCtx
end FQPencilPin3
