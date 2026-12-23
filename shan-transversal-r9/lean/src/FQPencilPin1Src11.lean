import FQPencilPin1Src10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1104 : Array Src := #[.base (.forbidden [(0,514),(2,36),(3,385)]),.base (.forbidden [(0,514),(1,25),(2,36)]),.base (.forbidden [(0,514),(2,36),(3,25)]),.base (.forbidden [(0,25),(1,516),(2,258)]),.base (.forbidden [(0,25),(1,516),(3,258)]),.base (.forbidden [(1,516),(2,258),(3,25)]),.base (.forbidden [(0,80),(2,520),(3,7)]),.base (.forbidden [(1,80),(2,520),(3,7)]),.base (.forbidden [(0,40),(1,80),(2,258),(3,132)]),.base (.forbidden [(0,514),(1,288),(2,132)]),.base (.forbidden [(0,514),(1,288),(3,132)]),.base (.forbidden [(0,514),(2,288),(3,132)])]
private theorem ok1104 : sourceBatch canon pool i pins db 1104 t1104=true := by decide +kernel
theorem src1116 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1116 := sourceExtend h (src1104 h) ok1104
private def t1116 : Array Src := #[.base (.forbidden [(0,514),(2,20),(3,385)]),.base (.forbidden [(0,514),(1,385),(3,20)]),.base (.forbidden [(0,514),(2,385),(3,20)]),.base (.forbidden [(0,72),(1,18),(3,544)]),.base (.forbidden [(0,72),(2,18),(3,544)]),.base (.forbidden [(1,72),(2,18),(3,544)]),.base (.forbidden [(0,514),(1,40),(2,385)]),.base (.forbidden [(0,514),(1,40),(3,385)]),.base (.forbidden [(0,25),(2,68),(3,544)]),.base (.forbidden [(0,68),(1,25),(3,544)]),.base (.forbidden [(1,25),(2,68),(3,544)]),.base (.forbidden [(0,514),(1,25),(2,260)])]
private theorem ok1116 : sourceBatch canon pool i pins db 1116 t1116=true := by decide +kernel
theorem src1128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1128 := sourceExtend h (src1116 h) ok1116
private def t1128 : Array Src := #[.base (.forbidden [(0,514),(1,25),(3,260)]),.base (.forbidden [(0,514),(2,260),(3,25)]),.base (.forbidden [(0,514),(1,25),(3,68)]),.base (.forbidden [(0,514),(2,68),(3,25)]),.base (.forbidden [(0,97),(1,516),(2,272)]),.base (.forbidden [(0,97),(1,516),(3,272)]),.base (.forbidden [(0,272),(1,516),(2,97)]),.base (.forbidden [(0,272),(1,516),(3,10)]),.base (.forbidden [(1,516),(2,272),(3,10)]),.base (.forbidden [(1,516),(2,66),(3,385)]),.base (.forbidden [(1,516),(2,385),(3,66)]),.base (.forbidden [(0,385),(1,516),(2,34)])]
private theorem ok1128 : sourceBatch canon pool i pins db 1128 t1128=true := by decide +kernel
theorem src1140 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1140 := sourceExtend h (src1128 h) ok1128
private def t1140 : Array Src := #[.base (.forbidden [(1,516),(2,34),(3,385)]),.base (.forbidden [(0,25),(1,258),(3,544)]),.base (.forbidden [(1,25),(2,258),(3,544)]),.base (.forbidden [(0,514),(1,25),(3,320)]),.base (.forbidden [(0,514),(1,320),(3,25)]),.base (.forbidden [(0,514),(2,320),(3,25)]),.base (.forbidden [(0,97),(1,516),(2,258)]),.base (.forbidden [(0,97),(1,516),(3,258)]),.base (.forbidden [(1,516),(2,97),(3,258)]),.base (.forbidden [(0,97),(1,516),(3,10)]),.base (.forbidden [(1,516),(2,97),(3,10)]),.base (.forbidden [(0,80),(1,385),(2,520)])]
private theorem ok1140 : sourceBatch canon pool i pins db 1140 t1140=true := by decide +kernel
theorem src1152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1152 := sourceExtend h (src1140 h) ok1140
private def t1152 : Array Src := #[.base (.forbidden [(0,385),(1,80),(2,520)]),.base (.forbidden [(1,385),(2,520),(3,80)]),.base (.forbidden [(0,20),(2,520),(3,385)]),.base (.forbidden [(0,385),(2,520),(3,20)]),.base (.forbidden [(0,514),(1,80),(2,385)]),.base (.forbidden [(0,514),(1,80),(3,385)]),.base (.forbidden [(0,514),(1,385),(2,80)]),.base (.forbidden [(0,514),(2,80),(3,385)]),.base (.forbidden [(0,514),(1,385),(3,80)]),.base (.forbidden [(0,514),(2,385),(3,80)]),.base (.given (0,514)),.base (.given (1,516))]
private theorem ok1152 : sourceBatch canon pool i pins db 1152 t1152=true := by decide +kernel
theorem src1164 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1164 := sourceExtend h (src1152 h) ok1152
private def t1164 : Array Src := #[.base (.given (2,520)),.base (.given (3,544))]
private theorem ok1164 : sourceBatch canon pool i pins db 1164 t1164=true := by decide +kernel
theorem src1166 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1166 := sourceExtend h (src1164 h) ok1164
end FQPencilPin1
