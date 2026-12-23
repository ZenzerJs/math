import FiveSortedSrc144

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9280 : Array Src := #[.base (.forbidden [(1,24),(2,192),(0,258),(3,513)]),.base (.forbidden [(1,24),(2,192),(3,258),(0,513)]),.base (.forbidden [(1,24),(3,192),(0,258),(2,513)]),.base (.forbidden [(2,24),(1,192),(3,258),(0,513)]),.base (.forbidden [(2,24),(3,192),(0,258),(1,513)]),.base (.forbidden [(2,24),(3,192),(1,258),(0,513)]),.base (.forbidden [(3,24),(1,192),(0,258),(2,513)]),.base (.forbidden [(3,24),(2,192),(0,258),(1,513)])]
private theorem ok9280 : sourceBatch canon pool i pins db 9280 t9280=true := by decide +kernel
theorem src9288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9288 := sourceExtend h (src9280 h) ok9280
private def t9288 : Array Src := #[.base (.forbidden [(3,24),(2,192),(1,258),(0,513)]),.base (.forbidden [(1,36),(2,72),(0,129),(3,258)]),.base (.forbidden [(1,36),(3,72),(0,129),(2,258)]),.base (.forbidden [(2,36),(1,72),(0,129),(3,258)]),.base (.forbidden [(2,36),(3,72),(0,129),(1,258)]),.base (.forbidden [(3,36),(1,72),(0,129),(2,258)]),.base (.forbidden [(1,36),(2,72),(0,129),(3,272)]),.base (.forbidden [(1,36),(3,72),(0,129),(2,272)])]
private theorem ok9288 : sourceBatch canon pool i pins db 9288 t9288=true := by decide +kernel
theorem src9296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9296 := sourceExtend h (src9288 h) ok9288
private def t9296 : Array Src := #[.base (.forbidden [(2,36),(1,72),(0,129),(3,272)]),.base (.forbidden [(2,36),(3,72),(0,129),(1,272)]),.base (.forbidden [(3,36),(1,72),(0,129),(2,272)]),.base (.forbidden [(3,36),(2,72),(0,129),(1,272)]),.base (.forbidden [(1,36),(3,72),(0,129),(2,514)]),.base (.forbidden [(2,36),(1,72),(0,129),(3,514)]),.base (.forbidden [(2,36),(3,72),(0,129),(1,514)]),.base (.forbidden [(3,36),(1,72),(0,129),(2,514)])]
private theorem ok9296 : sourceBatch canon pool i pins db 9296 t9296=true := by decide +kernel
theorem src9304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9304 := sourceExtend h (src9296 h) ok9296
private def t9304 : Array Src := #[.base (.forbidden [(3,36),(2,72),(0,129),(1,514)]),.base (.forbidden [(1,36),(2,72),(0,129),(3,528)]),.base (.forbidden [(1,36),(3,72),(0,129),(2,528)]),.base (.forbidden [(2,36),(1,72),(0,129),(3,528)]),.base (.forbidden [(2,36),(3,72),(0,129),(1,528)]),.base (.forbidden [(3,36),(1,72),(0,129),(2,528)]),.base (.forbidden [(3,36),(2,72),(0,129),(1,528)]),.base (.forbidden [(0,36),(3,72),(1,130),(2,257)])]
private theorem ok9304 : sourceBatch canon pool i pins db 9304 t9304=true := by decide +kernel
theorem src9312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9312 := sourceExtend h (src9304 h) ok9304
private def t9312 : Array Src := #[.base (.forbidden [(1,36),(2,72),(0,130),(3,257)]),.base (.forbidden [(1,36),(3,72),(0,130),(2,257)]),.base (.forbidden [(2,36),(0,72),(1,130),(3,257)]),.base (.forbidden [(2,36),(3,72),(0,130),(1,257)]),.base (.forbidden [(3,36),(0,72),(1,130),(2,257)]),.base (.forbidden [(3,36),(1,72),(0,130),(2,257)]),.base (.forbidden [(0,36),(2,72),(1,130),(3,272)]),.base (.forbidden [(1,36),(2,72),(0,130),(3,272)])]
private theorem ok9312 : sourceBatch canon pool i pins db 9312 t9312=true := by decide +kernel
theorem src9320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9320 := sourceExtend h (src9312 h) ok9312
private def t9320 : Array Src := #[.base (.forbidden [(2,36),(1,72),(0,130),(3,272)]),.base (.forbidden [(3,36),(0,72),(1,130),(2,272)]),.base (.forbidden [(3,36),(1,72),(0,130),(2,272)]),.base (.forbidden [(3,36),(2,72),(0,130),(1,272)]),.base (.forbidden [(3,36),(2,72),(1,130),(0,272)]),.base (.forbidden [(0,36),(2,72),(1,130),(3,513)]),.base (.forbidden [(1,36),(2,72),(0,130),(3,513)]),.base (.forbidden [(1,36),(3,72),(0,130),(2,513)])]
private theorem ok9320 : sourceBatch canon pool i pins db 9320 t9320=true := by decide +kernel
theorem src9328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9328 := sourceExtend h (src9320 h) ok9320
private def t9328 : Array Src := #[.base (.forbidden [(2,36),(0,72),(1,130),(3,513)]),.base (.forbidden [(3,36),(0,72),(1,130),(2,513)]),.base (.forbidden [(3,36),(1,72),(0,130),(2,513)]),.base (.forbidden [(3,36),(2,72),(0,130),(1,513)]),.base (.forbidden [(0,36),(2,72),(1,130),(3,528)]),.base (.forbidden [(0,36),(3,72),(1,130),(2,528)]),.base (.forbidden [(1,36),(3,72),(0,130),(2,528)]),.base (.forbidden [(2,36),(0,72),(1,130),(3,528)])]
private theorem ok9328 : sourceBatch canon pool i pins db 9328 t9328=true := by decide +kernel
theorem src9336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9336 := sourceExtend h (src9328 h) ok9328
private def t9336 : Array Src := #[.base (.forbidden [(2,36),(3,72),(0,130),(1,528)]),.base (.forbidden [(2,36),(3,72),(1,130),(0,528)]),.base (.forbidden [(3,36),(0,72),(1,130),(2,528)]),.base (.forbidden [(3,36),(1,72),(0,130),(2,528)]),.base (.forbidden [(3,36),(2,72),(0,130),(1,528)]),.base (.forbidden [(3,36),(2,72),(1,130),(0,528)]),.base (.forbidden [(0,36),(1,72),(2,144),(3,257)]),.base (.forbidden [(0,36),(2,72),(1,144),(3,257)])]
private theorem ok9336 : sourceBatch canon pool i pins db 9336 t9336=true := by decide +kernel
theorem src9344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9344 := sourceExtend h (src9336 h) ok9336
end FiveSorted
