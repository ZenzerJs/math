import FiveSortedSrc143

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9216 : Array Src := #[.base (.forbidden [(3,24),(1,130),(0,288),(2,513)]),.base (.forbidden [(0,24),(1,130),(2,320),(3,513)]),.base (.forbidden [(0,24),(1,130),(3,320),(2,513)]),.base (.forbidden [(2,24),(0,130),(1,320),(3,513)]),.base (.forbidden [(2,24),(0,130),(3,320),(1,513)]),.base (.forbidden [(2,24),(1,130),(0,320),(3,513)]),.base (.forbidden [(3,24),(0,130),(1,320),(2,513)]),.base (.forbidden [(3,24),(0,130),(2,320),(1,513)])]
private theorem ok9216 : sourceBatch canon pool i pins db 9216 t9216=true := by decide +kernel
theorem src9224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9224 := sourceExtend h (src9216 h) ok9216
private def t9224 : Array Src := #[.base (.forbidden [(3,24),(1,130),(0,320),(2,513)]),.base (.forbidden [(0,24),(1,132),(3,257),(2,514)]),.base (.forbidden [(2,24),(0,132),(1,257),(3,514)]),.base (.forbidden [(2,24),(0,132),(3,257),(1,514)]),.base (.forbidden [(2,24),(1,132),(0,257),(3,514)]),.base (.forbidden [(3,24),(0,132),(2,257),(1,514)]),.base (.forbidden [(3,24),(1,132),(0,257),(2,514)]),.base (.forbidden [(3,24),(1,132),(2,257),(0,514)])]
private theorem ok9224 : sourceBatch canon pool i pins db 9224 t9224=true := by decide +kernel
theorem src9232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9232 := sourceExtend h (src9224 h) ok9224
private def t9232 : Array Src := #[.base (.forbidden [(0,24),(1,132),(2,258),(3,513)]),.base (.forbidden [(0,24),(1,132),(3,258),(2,513)]),.base (.forbidden [(0,24),(2,132),(3,258),(1,513)]),.base (.forbidden [(1,24),(2,132),(0,258),(3,513)]),.base (.forbidden [(2,24),(0,132),(1,258),(3,513)]),.base (.forbidden [(2,24),(0,132),(3,258),(1,513)]),.base (.forbidden [(2,24),(1,132),(3,258),(0,513)]),.base (.forbidden [(3,24),(0,132),(1,258),(2,513)])]
private theorem ok9232 : sourceBatch canon pool i pins db 9232 t9232=true := by decide +kernel
theorem src9240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9240 := sourceExtend h (src9232 h) ok9232
private def t9240 : Array Src := #[.base (.forbidden [(3,24),(1,132),(2,258),(0,513)]),.base (.forbidden [(3,24),(2,132),(0,258),(1,513)]),.base (.forbidden [(0,24),(1,160),(3,257),(2,514)]),.base (.forbidden [(0,24),(2,160),(1,257),(3,514)]),.base (.forbidden [(0,24),(2,160),(3,257),(1,514)]),.base (.forbidden [(1,24),(2,160),(0,257),(3,514)]),.base (.forbidden [(1,24),(2,160),(3,257),(0,514)]),.base (.forbidden [(2,24),(1,160),(0,257),(3,514)])]
private theorem ok9240 : sourceBatch canon pool i pins db 9240 t9240=true := by decide +kernel
theorem src9248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9248 := sourceExtend h (src9240 h) ok9240
private def t9248 : Array Src := #[.base (.forbidden [(2,24),(1,160),(3,257),(0,514)]),.base (.forbidden [(3,24),(1,160),(0,257),(2,514)]),.base (.forbidden [(3,24),(1,160),(2,257),(0,514)]),.base (.forbidden [(3,24),(2,160),(0,257),(1,514)]),.base (.forbidden [(3,24),(2,160),(1,257),(0,514)]),.base (.forbidden [(0,24),(2,160),(1,258),(3,513)]),.base (.forbidden [(0,24),(2,160),(3,258),(1,513)]),.base (.forbidden [(1,24),(2,160),(3,258),(0,513)])]
private theorem ok9248 : sourceBatch canon pool i pins db 9248 t9248=true := by decide +kernel
theorem src9256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9256 := sourceExtend h (src9248 h) ok9248
private def t9256 : Array Src := #[.base (.forbidden [(2,24),(1,160),(0,258),(3,513)]),.base (.forbidden [(2,24),(1,160),(3,258),(0,513)]),.base (.forbidden [(3,24),(1,160),(0,258),(2,513)]),.base (.forbidden [(3,24),(1,160),(2,258),(0,513)]),.base (.forbidden [(3,24),(2,160),(0,258),(1,513)]),.base (.forbidden [(3,24),(2,160),(1,258),(0,513)]),.base (.forbidden [(0,24),(2,192),(1,257),(3,514)]),.base (.forbidden [(0,24),(2,192),(3,257),(1,514)])]
private theorem ok9256 : sourceBatch canon pool i pins db 9256 t9256=true := by decide +kernel
theorem src9264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9264 := sourceExtend h (src9256 h) ok9256
private def t9264 : Array Src := #[.base (.forbidden [(0,24),(3,192),(1,257),(2,514)]),.base (.forbidden [(0,24),(3,192),(2,257),(1,514)]),.base (.forbidden [(1,24),(2,192),(0,257),(3,514)]),.base (.forbidden [(1,24),(2,192),(3,257),(0,514)]),.base (.forbidden [(1,24),(3,192),(0,257),(2,514)]),.base (.forbidden [(2,24),(1,192),(3,257),(0,514)]),.base (.forbidden [(2,24),(3,192),(0,257),(1,514)]),.base (.forbidden [(2,24),(3,192),(1,257),(0,514)])]
private theorem ok9264 : sourceBatch canon pool i pins db 9264 t9264=true := by decide +kernel
theorem src9272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9272 := sourceExtend h (src9264 h) ok9264
private def t9272 : Array Src := #[.base (.forbidden [(3,24),(1,192),(0,257),(2,514)]),.base (.forbidden [(3,24),(2,192),(0,257),(1,514)]),.base (.forbidden [(3,24),(2,192),(1,257),(0,514)]),.base (.forbidden [(0,24),(1,192),(3,258),(2,513)]),.base (.forbidden [(0,24),(2,192),(1,258),(3,513)]),.base (.forbidden [(0,24),(2,192),(3,258),(1,513)]),.base (.forbidden [(0,24),(3,192),(1,258),(2,513)]),.base (.forbidden [(0,24),(3,192),(2,258),(1,513)])]
private theorem ok9272 : sourceBatch canon pool i pins db 9272 t9272=true := by decide +kernel
theorem src9280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9280 := sourceExtend h (src9272 h) ok9272
end FiveSorted
