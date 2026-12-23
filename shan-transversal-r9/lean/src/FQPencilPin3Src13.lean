import FQPencilPin3Src12

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1308 : Array Src := #[.base (.forbidden [(0,80),(1,40),(2,132),(3,258)]),.base (.forbidden [(0,80),(1,40),(2,258),(3,132)]),.base (.forbidden [(0,513),(1,40),(2,80),(3,132)]),.base (.forbidden [(0,513),(1,40),(2,132),(3,80)]),.base (.forbidden [(0,513),(1,144),(2,36),(3,66)]),.base (.forbidden [(0,132),(1,514),(2,288)]),.base (.forbidden [(0,288),(1,514),(2,132)]),.base (.forbidden [(0,288),(1,514),(3,132)]),.base (.forbidden [(1,514),(2,288),(3,132)]),.base (.forbidden [(0,20),(1,514),(3,385)]),.base (.forbidden [(1,514),(2,20),(3,385)]),.base (.forbidden [(1,514),(2,385),(3,20)])]
private theorem ok1308 : sourceBatch canon pool i pins db 1308 t1308=true := by decide +kernel
theorem src1320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1320 := sourceExtend h (src1308 h) ok1308
private def t1320 : Array Src := #[.base (.forbidden [(0,18),(1,72),(3,544)]),.base (.forbidden [(0,72),(2,18),(3,544)]),.base (.forbidden [(1,72),(2,18),(3,544)]),.base (.forbidden [(0,34),(1,72),(2,385)]),.base (.forbidden [(0,34),(2,385),(3,72)]),.base (.forbidden [(0,72),(1,385),(2,34)]),.base (.forbidden [(1,385),(2,34),(3,72)]),.base (.forbidden [(0,40),(1,514),(2,385)]),.base (.forbidden [(0,40),(1,514),(3,385)]),.base (.forbidden [(0,68),(1,25),(3,544)]),.base (.forbidden [(1,25),(2,68),(3,544)]),.base (.forbidden [(0,260),(1,514),(3,25)])]
private theorem ok1320 : sourceBatch canon pool i pins db 1320 t1320=true := by decide +kernel
theorem src1332 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1332 := sourceExtend h (src1320 h) ok1320
private def t1332 : Array Src := #[.base (.forbidden [(1,514),(2,260),(3,25)]),.base (.forbidden [(0,68),(1,514),(3,25)]),.base (.forbidden [(1,514),(2,68),(3,25)]),.base (.forbidden [(0,288),(1,68),(3,25)]),.base (.forbidden [(0,258),(1,25),(3,544)]),.base (.forbidden [(1,25),(2,258),(3,544)]),.base (.forbidden [(0,320),(1,514),(3,25)]),.base (.forbidden [(1,514),(2,320),(3,25)]),.base (.forbidden [(0,10),(1,272),(2,97)]),.base (.forbidden [(1,272),(2,97),(3,10)]),.base (.forbidden [(1,97),(2,20),(3,258)]),.base (.forbidden [(0,80),(1,385),(2,520)])]
private theorem ok1332 : sourceBatch canon pool i pins db 1332 t1332=true := by decide +kernel
theorem src1344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1344 := sourceExtend h (src1332 h) ok1332
private def t1344 : Array Src := #[.base (.forbidden [(1,80),(2,520),(3,385)]),.base (.forbidden [(1,385),(2,520),(3,80)]),.base (.forbidden [(1,20),(2,520),(3,385)]),.base (.forbidden [(1,385),(2,520),(3,20)]),.base (.forbidden [(0,80),(1,514),(2,385)]),.base (.forbidden [(0,80),(1,514),(3,385)]),.base (.forbidden [(1,514),(2,80),(3,385)]),.base (.forbidden [(1,514),(2,385),(3,80)]),.base (.given (0,513)),.base (.given (1,514)),.base (.given (2,520)),.base (.given (3,544))]
private theorem ok1344 : sourceBatch canon pool i pins db 1344 t1344=true := by decide +kernel
theorem src1356 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1356 := sourceExtend h (src1344 h) ok1344
end FQPencilPin3
