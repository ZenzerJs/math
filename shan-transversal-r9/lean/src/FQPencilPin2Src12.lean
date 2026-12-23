import FQPencilPin2Src11

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1200 : Array Src := #[.base (.forbidden [(0,385),(2,34),(3,528)]),.base (.forbidden [(1,385),(2,34),(3,528)]),.base (.forbidden [(0,514),(1,25),(2,320)]),.base (.forbidden [(0,514),(1,25),(3,320)]),.base (.forbidden [(0,97),(1,516),(3,258)]),.base (.forbidden [(1,516),(2,97),(3,258)]),.base (.forbidden [(1,516),(2,258),(3,97)]),.base (.forbidden [(0,97),(1,516),(3,10)]),.base (.forbidden [(1,516),(2,97),(3,10)]),.base (.forbidden [(0,80),(1,385),(2,520)]),.base (.forbidden [(0,385),(1,80),(2,520)]),.base (.forbidden [(0,20),(1,385),(2,520)])]
private theorem ok1200 : sourceBatch canon pool i pins db 1200 t1200=true := by decide +kernel
theorem src1212 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1212 := sourceExtend h (src1200 h) ok1200
private def t1212 : Array Src := #[.base (.forbidden [(0,514),(1,80),(2,385)]),.base (.forbidden [(0,514),(1,80),(3,385)]),.base (.forbidden [(0,514),(1,385),(2,80)]),.base (.forbidden [(0,514),(2,80),(3,385)]),.base (.given (0,514)),.base (.given (1,516)),.base (.given (2,520)),.base (.given (3,528))]
private theorem ok1212 : sourceBatch canon pool i pins db 1212 t1212=true := by decide +kernel
theorem src1220 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1220 := sourceExtend h (src1212 h) ok1212
end FQPencilPin2
