import FiveSortedSrc146

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9408 : Array Src := #[.base (.forbidden [(3,36),(0,72),(1,258),(2,528)]),.base (.forbidden [(0,36),(2,72),(1,272),(3,513)]),.base (.forbidden [(1,36),(0,72),(3,272),(2,513)]),.base (.forbidden [(2,36),(3,72),(0,272),(1,513)]),.base (.forbidden [(3,36),(0,72),(1,272),(2,513)]),.base (.forbidden [(3,36),(0,72),(2,272),(1,513)]),.base (.forbidden [(3,36),(1,72),(0,272),(2,513)]),.base (.forbidden [(3,36),(1,72),(2,272),(0,513)])]
private theorem ok9408 : sourceBatch canon pool i pins db 9408 t9408=true := by decide +kernel
theorem src9416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9416 := sourceExtend h (src9408 h) ok9408
private def t9416 : Array Src := #[.base (.forbidden [(3,36),(2,72),(0,272),(1,513)]),.base (.forbidden [(0,36),(1,72),(3,272),(2,514)]),.base (.forbidden [(0,36),(2,72),(3,272),(1,514)]),.base (.forbidden [(1,36),(0,72),(2,272),(3,514)]),.base (.forbidden [(1,36),(0,72),(3,272),(2,514)]),.base (.forbidden [(1,36),(2,72),(0,272),(3,514)]),.base (.forbidden [(2,36),(1,72),(0,272),(3,514)]),.base (.forbidden [(3,36),(0,72),(1,272),(2,514)])]
private theorem ok9416 : sourceBatch canon pool i pins db 9416 t9416=true := by decide +kernel
theorem src9424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9424 := sourceExtend h (src9416 h) ok9416
private def t9424 : Array Src := #[.base (.forbidden [(3,36),(0,72),(2,272),(1,514)]),.base (.forbidden [(3,36),(1,72),(0,272),(2,514)]),.base (.forbidden [(3,36),(2,72),(0,272),(1,514)]),.base (.forbidden [(1,36),(2,80),(0,129),(3,258)]),.base (.forbidden [(1,36),(3,80),(0,129),(2,258)]),.base (.forbidden [(2,36),(1,80),(0,129),(3,258)]),.base (.forbidden [(2,36),(3,80),(0,129),(1,258)]),.base (.forbidden [(3,36),(1,80),(0,129),(2,258)])]
private theorem ok9424 : sourceBatch canon pool i pins db 9424 t9424=true := by decide +kernel
theorem src9432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9432 := sourceExtend h (src9424 h) ok9424
private def t9432 : Array Src := #[.base (.forbidden [(1,36),(2,80),(0,129),(3,264)]),.base (.forbidden [(2,36),(1,80),(0,129),(3,264)]),.base (.forbidden [(2,36),(3,80),(0,129),(1,264)]),.base (.forbidden [(3,36),(1,80),(0,129),(2,264)]),.base (.forbidden [(3,36),(2,80),(0,129),(1,264)]),.base (.forbidden [(1,36),(2,80),(0,129),(3,514)]),.base (.forbidden [(1,36),(3,80),(0,129),(2,514)]),.base (.forbidden [(2,36),(1,80),(0,129),(3,514)])]
private theorem ok9432 : sourceBatch canon pool i pins db 9432 t9432=true := by decide +kernel
theorem src9440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9440 := sourceExtend h (src9432 h) ok9432
private def t9440 : Array Src := #[.base (.forbidden [(2,36),(3,80),(0,129),(1,514)]),.base (.forbidden [(3,36),(1,80),(0,129),(2,514)]),.base (.forbidden [(1,36),(2,80),(0,129),(3,520)]),.base (.forbidden [(1,36),(3,80),(0,129),(2,520)]),.base (.forbidden [(2,36),(1,80),(0,129),(3,520)]),.base (.forbidden [(2,36),(3,80),(0,129),(1,520)]),.base (.forbidden [(3,36),(1,80),(0,129),(2,520)]),.base (.forbidden [(3,36),(2,80),(0,129),(1,520)])]
private theorem ok9440 : sourceBatch canon pool i pins db 9440 t9440=true := by decide +kernel
theorem src9448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9448 := sourceExtend h (src9440 h) ok9440
private def t9448 : Array Src := #[.base (.forbidden [(0,36),(3,80),(1,130),(2,257)]),.base (.forbidden [(2,36),(0,80),(1,130),(3,257)]),.base (.forbidden [(2,36),(1,80),(0,130),(3,257)]),.base (.forbidden [(2,36),(3,80),(0,130),(1,257)]),.base (.forbidden [(3,36),(0,80),(1,130),(2,257)]),.base (.forbidden [(3,36),(1,80),(0,130),(2,257)]),.base (.forbidden [(0,36),(3,80),(1,130),(2,264)]),.base (.forbidden [(1,36),(2,80),(0,130),(3,264)])]
private theorem ok9448 : sourceBatch canon pool i pins db 9448 t9448=true := by decide +kernel
theorem src9456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9456 := sourceExtend h (src9448 h) ok9448
private def t9456 : Array Src := #[.base (.forbidden [(2,36),(0,80),(1,130),(3,264)]),.base (.forbidden [(2,36),(1,80),(0,130),(3,264)]),.base (.forbidden [(2,36),(3,80),(0,130),(1,264)]),.base (.forbidden [(2,36),(3,80),(1,130),(0,264)]),.base (.forbidden [(3,36),(0,80),(1,130),(2,264)]),.base (.forbidden [(3,36),(1,80),(0,130),(2,264)]),.base (.forbidden [(3,36),(2,80),(0,130),(1,264)]),.base (.forbidden [(3,36),(2,80),(1,130),(0,264)])]
private theorem ok9456 : sourceBatch canon pool i pins db 9456 t9456=true := by decide +kernel
theorem src9464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9464 := sourceExtend h (src9456 h) ok9456
private def t9464 : Array Src := #[.base (.forbidden [(0,36),(2,80),(1,130),(3,513)]),.base (.forbidden [(1,36),(3,80),(0,130),(2,513)]),.base (.forbidden [(2,36),(0,80),(1,130),(3,513)]),.base (.forbidden [(2,36),(1,80),(0,130),(3,513)]),.base (.forbidden [(2,36),(3,80),(0,130),(1,513)]),.base (.forbidden [(3,36),(0,80),(1,130),(2,513)]),.base (.forbidden [(0,36),(2,80),(1,130),(3,520)]),.base (.forbidden [(1,36),(2,80),(0,130),(3,520)])]
private theorem ok9464 : sourceBatch canon pool i pins db 9464 t9464=true := by decide +kernel
theorem src9472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9472 := sourceExtend h (src9464 h) ok9464
end FiveSorted
