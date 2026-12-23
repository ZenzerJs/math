import FQPencilPin0Src12

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1308 : Array Src := #[.base (.forbidden [(0,514),(1,385),(3,80)]),.base (.forbidden [(0,514),(2,385),(3,80)]),.base (.given (0,514)),.base (.given (1,520)),.base (.given (2,544)),.base (.given (3,640))]
private theorem ok1308 : sourceBatch canon pool i pins db 1308 t1308=true := by decide +kernel
theorem src1314 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1314 := sourceExtend h (src1308 h) ok1308
end FQPencilPin0
