import FQPencilPin4Src13

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1404 : Array Src := #[.base (.forbidden [(0,288),(1,514),(3,132)]),.base (.forbidden [(1,514),(2,288),(3,132)]),.base (.forbidden [(0,20),(1,514),(2,385)]),.base (.forbidden [(0,20),(1,514),(3,385)]),.base (.forbidden [(1,514),(2,385),(3,20)]),.base (.forbidden [(0,40),(1,514),(2,385)]),.base (.forbidden [(0,40),(1,514),(3,385)]),.base (.forbidden [(1,514),(2,40),(3,385)]),.base (.forbidden [(1,12),(2,18),(3,97)]),.base (.forbidden [(1,12),(2,97),(3,18)]),.base (.forbidden [(1,12),(2,97),(3,144)]),.base (.forbidden [(0,260),(1,514),(2,25)])]
private theorem ok1404 : sourceBatch canon pool i pins db 1404 t1404=true := by decide +kernel
theorem src1416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1416 := sourceExtend h (src1404 h) ok1404
private def t1416 : Array Src := #[.base (.forbidden [(1,514),(2,25),(3,260)]),.base (.forbidden [(0,34),(1,25),(3,260)]),.base (.forbidden [(0,68),(1,514),(2,25)]),.base (.forbidden [(1,514),(2,25),(3,68)]),.base (.forbidden [(0,288),(1,68),(2,25)]),.base (.forbidden [(1,97),(2,516),(3,272)]),.base (.forbidden [(1,272),(2,516),(3,97)]),.base (.forbidden [(0,10),(1,272),(2,516)]),.base (.forbidden [(0,10),(2,516),(3,272)]),.base (.forbidden [(0,66),(2,516),(3,385)]),.base (.forbidden [(1,385),(2,516),(3,66)]),.base (.forbidden [(0,34),(2,516),(3,385)])]
private theorem ok1416 : sourceBatch canon pool i pins db 1416 t1416=true := by decide +kernel
theorem src1428 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1428 := sourceExtend h (src1416 h) ok1416
private def t1428 : Array Src := #[.base (.forbidden [(1,385),(2,516),(3,34)]),.base (.forbidden [(0,320),(1,514),(2,25)]),.base (.forbidden [(1,514),(2,25),(3,320)]),.base (.forbidden [(1,97),(2,258),(3,20)]),.base (.forbidden [(0,258),(1,97),(2,516)]),.base (.forbidden [(1,97),(2,516),(3,258)]),.base (.forbidden [(0,258),(2,516),(3,97)]),.base (.forbidden [(0,10),(1,97),(2,516)]),.base (.forbidden [(0,10),(2,516),(3,97)]),.base (.forbidden [(0,80),(2,385),(3,520)]),.base (.forbidden [(1,80),(2,385),(3,520)]),.base (.forbidden [(1,385),(2,80),(3,520)])]
private theorem ok1428 : sourceBatch canon pool i pins db 1428 t1428=true := by decide +kernel
theorem src1440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1440 := sourceExtend h (src1428 h) ok1428
private def t1440 : Array Src := #[.base (.forbidden [(0,20),(1,385),(3,520)]),.base (.forbidden [(0,20),(2,385),(3,520)]),.base (.forbidden [(1,20),(2,385),(3,520)]),.base (.forbidden [(0,80),(1,514),(3,385)]),.base (.forbidden [(1,514),(2,80),(3,385)]),.base (.forbidden [(1,514),(2,385),(3,80)]),.base (.given (0,513)),.base (.given (1,514)),.base (.given (2,516)),.base (.given (3,520))]
private theorem ok1440 : sourceBatch canon pool i pins db 1440 t1440=true := by decide +kernel
theorem src1450 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1450 := sourceExtend h (src1440 h) ok1440
end FQPencilPin4
