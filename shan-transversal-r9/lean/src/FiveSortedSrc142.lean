import FiveSortedSrc141

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9088 : Array Src := #[.base (.forbidden [(2,24),(0,96),(1,132),(3,258)]),.base (.forbidden [(2,24),(1,96),(0,132),(3,258)]),.base (.forbidden [(2,24),(3,96),(1,132),(0,258)]),.base (.forbidden [(3,24),(0,96),(1,132),(2,258)]),.base (.forbidden [(3,24),(1,96),(2,132),(0,258)]),.base (.forbidden [(3,24),(2,96),(1,132),(0,258)]),.base (.forbidden [(0,24),(3,96),(1,132),(2,513)]),.base (.forbidden [(1,24),(0,96),(2,132),(3,513)])]
private theorem ok9088 : sourceBatch canon pool i pins db 9088 t9088=true := by decide +kernel
theorem src9096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9096 := sourceExtend h (src9088 h) ok9088
private def t9096 : Array Src := #[.base (.forbidden [(1,24),(3,96),(0,132),(2,513)]),.base (.forbidden [(2,24),(0,96),(1,132),(3,513)]),.base (.forbidden [(2,24),(3,96),(1,132),(0,513)]),.base (.forbidden [(3,24),(0,96),(2,132),(1,513)]),.base (.forbidden [(3,24),(2,96),(0,132),(1,513)]),.base (.forbidden [(3,24),(2,96),(1,132),(0,513)]),.base (.forbidden [(0,24),(1,96),(2,132),(3,514)]),.base (.forbidden [(0,24),(2,96),(1,132),(3,514)])]
private theorem ok9096 : sourceBatch canon pool i pins db 9096 t9096=true := by decide +kernel
theorem src9104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9104 := sourceExtend h (src9096 h) ok9096
private def t9104 : Array Src := #[.base (.forbidden [(0,24),(3,96),(1,132),(2,514)]),.base (.forbidden [(1,24),(0,96),(2,132),(3,514)]),.base (.forbidden [(2,24),(0,96),(1,132),(3,514)]),.base (.forbidden [(2,24),(1,96),(0,132),(3,514)]),.base (.forbidden [(3,24),(0,96),(1,132),(2,514)]),.base (.forbidden [(3,24),(1,96),(2,132),(0,514)]),.base (.forbidden [(3,24),(2,96),(1,132),(0,514)]),.base (.forbidden [(0,24),(1,96),(3,257),(2,514)])]
private theorem ok9104 : sourceBatch canon pool i pins db 9104 t9104=true := by decide +kernel
theorem src9112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9112 := sourceExtend h (src9104 h) ok9104
private def t9112 : Array Src := #[.base (.forbidden [(0,24),(3,96),(1,257),(2,514)]),.base (.forbidden [(1,24),(0,96),(3,257),(2,514)]),.base (.forbidden [(2,24),(0,96),(1,257),(3,514)]),.base (.forbidden [(2,24),(1,96),(0,257),(3,514)]),.base (.forbidden [(2,24),(1,96),(3,257),(0,514)]),.base (.forbidden [(0,24),(1,96),(2,257),(3,516)]),.base (.forbidden [(0,24),(1,96),(3,257),(2,516)]),.base (.forbidden [(1,24),(0,96),(3,257),(2,516)])]
private theorem ok9112 : sourceBatch canon pool i pins db 9112 t9112=true := by decide +kernel
theorem src9120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9120 := sourceExtend h (src9112 h) ok9112
private def t9120 : Array Src := #[.base (.forbidden [(3,24),(1,96),(0,257),(2,516)]),.base (.forbidden [(0,24),(1,96),(3,258),(2,513)]),.base (.forbidden [(0,24),(2,96),(3,258),(1,513)]),.base (.forbidden [(0,24),(3,96),(1,258),(2,513)]),.base (.forbidden [(1,24),(0,96),(3,258),(2,513)]),.base (.forbidden [(1,24),(3,96),(0,258),(2,513)]),.base (.forbidden [(2,24),(0,96),(1,258),(3,513)]),.base (.forbidden [(2,24),(1,96),(0,258),(3,513)])]
private theorem ok9120 : sourceBatch canon pool i pins db 9120 t9120=true := by decide +kernel
theorem src9128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9128 := sourceExtend h (src9120 h) ok9120
private def t9128 : Array Src := #[.base (.forbidden [(3,24),(1,96),(0,258),(2,513)]),.base (.forbidden [(0,24),(1,96),(3,258),(2,516)]),.base (.forbidden [(1,24),(0,96),(3,258),(2,516)]),.base (.forbidden [(2,24),(0,96),(3,258),(1,516)]),.base (.forbidden [(2,24),(1,96),(0,258),(3,516)]),.base (.forbidden [(2,24),(3,96),(1,258),(0,516)]),.base (.forbidden [(3,24),(0,96),(1,258),(2,516)]),.base (.forbidden [(3,24),(0,96),(2,258),(1,516)])]
private theorem ok9128 : sourceBatch canon pool i pins db 9128 t9128=true := by decide +kernel
theorem src9136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9136 := sourceExtend h (src9128 h) ok9128
private def t9136 : Array Src := #[.base (.forbidden [(3,24),(1,96),(0,258),(2,516)]),.base (.forbidden [(3,24),(1,96),(2,258),(0,516)]),.base (.forbidden [(0,24),(2,96),(3,260),(1,513)]),.base (.forbidden [(2,24),(1,96),(0,260),(3,513)]),.base (.forbidden [(3,24),(0,96),(2,260),(1,513)]),.base (.forbidden [(3,24),(1,96),(0,260),(2,513)]),.base (.forbidden [(3,24),(1,96),(2,260),(0,513)]),.base (.forbidden [(3,24),(2,96),(0,260),(1,513)])]
private theorem ok9136 : sourceBatch canon pool i pins db 9136 t9136=true := by decide +kernel
theorem src9144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9144 := sourceExtend h (src9136 h) ok9136
private def t9144 : Array Src := #[.base (.forbidden [(1,24),(3,96),(2,260),(0,514)]),.base (.forbidden [(3,24),(0,96),(1,260),(2,514)]),.base (.forbidden [(3,24),(0,96),(2,260),(1,514)]),.base (.forbidden [(3,24),(1,96),(0,260),(2,514)]),.base (.forbidden [(3,24),(1,96),(2,260),(0,514)]),.base (.forbidden [(3,24),(2,96),(0,260),(1,514)]),.base (.forbidden [(1,24),(0,129),(2,258),(3,516)]),.base (.forbidden [(1,24),(0,129),(3,258),(2,516)])]
private theorem ok9144 : sourceBatch canon pool i pins db 9144 t9144=true := by decide +kernel
theorem src9152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9152 := sourceExtend h (src9144 h) ok9144
end FiveSorted
