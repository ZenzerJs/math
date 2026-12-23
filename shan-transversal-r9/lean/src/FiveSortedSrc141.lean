import FiveSortedSrc140

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9024 : Array Src := #[.base (.forbidden [(3,24),(2,68),(1,288),(0,514)]),.base (.forbidden [(1,24),(2,96),(0,129),(3,258)]),.base (.forbidden [(1,24),(3,96),(0,129),(2,258)]),.base (.forbidden [(2,24),(1,96),(0,129),(3,258)]),.base (.forbidden [(2,24),(3,96),(0,129),(1,258)]),.base (.forbidden [(3,24),(1,96),(0,129),(2,258)]),.base (.forbidden [(2,24),(1,96),(0,129),(3,260)]),.base (.forbidden [(2,24),(3,96),(0,129),(1,260)])]
private theorem ok9024 : sourceBatch canon pool i pins db 9024 t9024=true := by decide +kernel
theorem src9032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9032 := sourceExtend h (src9024 h) ok9024
private def t9032 : Array Src := #[.base (.forbidden [(3,24),(1,96),(0,129),(2,260)]),.base (.forbidden [(3,24),(2,96),(0,129),(1,260)]),.base (.forbidden [(1,24),(2,96),(0,129),(3,514)]),.base (.forbidden [(1,24),(3,96),(0,129),(2,514)]),.base (.forbidden [(2,24),(1,96),(0,129),(3,514)]),.base (.forbidden [(2,24),(3,96),(0,129),(1,514)]),.base (.forbidden [(3,24),(1,96),(0,129),(2,514)]),.base (.forbidden [(3,24),(2,96),(0,129),(1,514)])]
private theorem ok9032 : sourceBatch canon pool i pins db 9032 t9032=true := by decide +kernel
theorem src9040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9040 := sourceExtend h (src9032 h) ok9032
private def t9040 : Array Src := #[.base (.forbidden [(1,24),(2,96),(0,129),(3,516)]),.base (.forbidden [(1,24),(3,96),(0,129),(2,516)]),.base (.forbidden [(2,24),(1,96),(0,129),(3,516)]),.base (.forbidden [(2,24),(3,96),(0,129),(1,516)]),.base (.forbidden [(3,24),(1,96),(0,129),(2,516)]),.base (.forbidden [(0,24),(2,96),(1,130),(3,257)]),.base (.forbidden [(1,24),(2,96),(0,130),(3,257)]),.base (.forbidden [(2,24),(0,96),(1,130),(3,257)])]
private theorem ok9040 : sourceBatch canon pool i pins db 9040 t9040=true := by decide +kernel
theorem src9048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9048 := sourceExtend h (src9040 h) ok9040
private def t9048 : Array Src := #[.base (.forbidden [(2,24),(1,96),(0,130),(3,257)]),.base (.forbidden [(2,24),(3,96),(0,130),(1,257)]),.base (.forbidden [(3,24),(1,96),(0,130),(2,257)]),.base (.forbidden [(3,24),(2,96),(0,130),(1,257)]),.base (.forbidden [(1,24),(2,96),(0,130),(3,260)]),.base (.forbidden [(2,24),(0,96),(1,130),(3,260)]),.base (.forbidden [(2,24),(3,96),(1,130),(0,260)]),.base (.forbidden [(3,24),(0,96),(1,130),(2,260)])]
private theorem ok9048 : sourceBatch canon pool i pins db 9048 t9048=true := by decide +kernel
theorem src9056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9056 := sourceExtend h (src9048 h) ok9048
private def t9056 : Array Src := #[.base (.forbidden [(3,24),(1,96),(0,130),(2,260)]),.base (.forbidden [(3,24),(2,96),(0,130),(1,260)]),.base (.forbidden [(3,24),(2,96),(1,130),(0,260)]),.base (.forbidden [(0,24),(2,96),(1,130),(3,513)]),.base (.forbidden [(0,24),(3,96),(1,130),(2,513)]),.base (.forbidden [(1,24),(3,96),(0,130),(2,513)]),.base (.forbidden [(2,24),(0,96),(1,130),(3,513)]),.base (.forbidden [(2,24),(1,96),(0,130),(3,513)])]
private theorem ok9056 : sourceBatch canon pool i pins db 9056 t9056=true := by decide +kernel
theorem src9064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9064 := sourceExtend h (src9056 h) ok9056
private def t9064 : Array Src := #[.base (.forbidden [(2,24),(3,96),(0,130),(1,513)]),.base (.forbidden [(3,24),(1,96),(0,130),(2,513)]),.base (.forbidden [(3,24),(2,96),(0,130),(1,513)]),.base (.forbidden [(0,24),(2,96),(1,130),(3,516)]),.base (.forbidden [(0,24),(3,96),(1,130),(2,516)]),.base (.forbidden [(1,24),(3,96),(0,130),(2,516)]),.base (.forbidden [(2,24),(0,96),(1,130),(3,516)]),.base (.forbidden [(2,24),(1,96),(0,130),(3,516)])]
private theorem ok9064 : sourceBatch canon pool i pins db 9064 t9064=true := by decide +kernel
theorem src9072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9072 := sourceExtend h (src9064 h) ok9064
private def t9072 : Array Src := #[.base (.forbidden [(2,24),(3,96),(0,130),(1,516)]),.base (.forbidden [(2,24),(3,96),(1,130),(0,516)]),.base (.forbidden [(3,24),(0,96),(1,130),(2,516)]),.base (.forbidden [(3,24),(1,96),(0,130),(2,516)]),.base (.forbidden [(3,24),(2,96),(1,130),(0,516)]),.base (.forbidden [(0,24),(3,96),(1,132),(2,257)]),.base (.forbidden [(1,24),(0,96),(2,132),(3,257)]),.base (.forbidden [(2,24),(0,96),(1,132),(3,257)])]
private theorem ok9072 : sourceBatch canon pool i pins db 9072 t9072=true := by decide +kernel
theorem src9080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9080 := sourceExtend h (src9072 h) ok9072
private def t9080 : Array Src := #[.base (.forbidden [(2,24),(1,96),(0,132),(3,257)]),.base (.forbidden [(2,24),(3,96),(0,132),(1,257)]),.base (.forbidden [(2,24),(3,96),(1,132),(0,257)]),.base (.forbidden [(3,24),(0,96),(2,132),(1,257)]),.base (.forbidden [(0,24),(1,96),(2,132),(3,258)]),.base (.forbidden [(0,24),(2,96),(1,132),(3,258)]),.base (.forbidden [(0,24),(3,96),(1,132),(2,258)]),.base (.forbidden [(1,24),(3,96),(0,132),(2,258)])]
private theorem ok9080 : sourceBatch canon pool i pins db 9080 t9080=true := by decide +kernel
theorem src9088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9088 := sourceExtend h (src9080 h) ok9080
end FiveSorted
