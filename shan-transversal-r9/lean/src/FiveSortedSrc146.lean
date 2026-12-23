import FiveSortedSrc145

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9344 : Array Src := #[.base (.forbidden [(0,36),(3,72),(1,144),(2,257)]),.base (.forbidden [(0,36),(3,72),(2,144),(1,257)]),.base (.forbidden [(1,36),(0,72),(2,144),(3,257)]),.base (.forbidden [(1,36),(2,72),(0,144),(3,257)]),.base (.forbidden [(2,36),(0,72),(1,144),(3,257)]),.base (.forbidden [(2,36),(3,72),(0,144),(1,257)]),.base (.forbidden [(2,36),(3,72),(1,144),(0,257)]),.base (.forbidden [(3,36),(0,72),(1,144),(2,257)])]
private theorem ok9344 : sourceBatch canon pool i pins db 9344 t9344=true := by decide +kernel
theorem src9352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9352 := sourceExtend h (src9344 h) ok9344
private def t9352 : Array Src := #[.base (.forbidden [(3,36),(0,72),(2,144),(1,257)]),.base (.forbidden [(3,36),(1,72),(2,144),(0,257)]),.base (.forbidden [(0,36),(1,72),(2,144),(3,258)]),.base (.forbidden [(0,36),(2,72),(1,144),(3,258)]),.base (.forbidden [(0,36),(3,72),(1,144),(2,258)]),.base (.forbidden [(1,36),(0,72),(2,144),(3,258)]),.base (.forbidden [(1,36),(2,72),(0,144),(3,258)]),.base (.forbidden [(1,36),(3,72),(2,144),(0,258)])]
private theorem ok9352 : sourceBatch canon pool i pins db 9352 t9352=true := by decide +kernel
theorem src9360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9360 := sourceExtend h (src9352 h) ok9352
private def t9360 : Array Src := #[.base (.forbidden [(2,36),(0,72),(1,144),(3,258)]),.base (.forbidden [(2,36),(3,72),(1,144),(0,258)]),.base (.forbidden [(3,36),(0,72),(1,144),(2,258)]),.base (.forbidden [(3,36),(0,72),(2,144),(1,258)]),.base (.forbidden [(3,36),(1,72),(2,144),(0,258)]),.base (.forbidden [(0,36),(1,72),(2,144),(3,513)]),.base (.forbidden [(0,36),(3,72),(1,144),(2,513)]),.base (.forbidden [(0,36),(3,72),(2,144),(1,513)])]
private theorem ok9360 : sourceBatch canon pool i pins db 9360 t9360=true := by decide +kernel
theorem src9368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9368 := sourceExtend h (src9360 h) ok9360
private def t9368 : Array Src := #[.base (.forbidden [(1,36),(0,72),(2,144),(3,513)]),.base (.forbidden [(1,36),(3,72),(0,144),(2,513)]),.base (.forbidden [(1,36),(3,72),(2,144),(0,513)]),.base (.forbidden [(2,36),(0,72),(1,144),(3,513)]),.base (.forbidden [(2,36),(1,72),(0,144),(3,513)]),.base (.forbidden [(3,36),(0,72),(1,144),(2,513)]),.base (.forbidden [(3,36),(0,72),(2,144),(1,513)]),.base (.forbidden [(3,36),(2,72),(1,144),(0,513)])]
private theorem ok9368 : sourceBatch canon pool i pins db 9368 t9368=true := by decide +kernel
theorem src9376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9376 := sourceExtend h (src9368 h) ok9368
private def t9376 : Array Src := #[.base (.forbidden [(0,36),(1,72),(2,144),(3,514)]),.base (.forbidden [(0,36),(2,72),(1,144),(3,514)]),.base (.forbidden [(0,36),(3,72),(1,144),(2,514)]),.base (.forbidden [(0,36),(3,72),(2,144),(1,514)]),.base (.forbidden [(1,36),(0,72),(2,144),(3,514)]),.base (.forbidden [(1,36),(3,72),(0,144),(2,514)]),.base (.forbidden [(2,36),(0,72),(1,144),(3,514)]),.base (.forbidden [(3,36),(2,72),(1,144),(0,514)])]
private theorem ok9376 : sourceBatch canon pool i pins db 9376 t9376=true := by decide +kernel
theorem src9384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9384 := sourceExtend h (src9376 h) ok9376
private def t9384 : Array Src := #[.base (.forbidden [(0,36),(1,72),(2,257),(3,514)]),.base (.forbidden [(0,36),(1,72),(3,257),(2,514)]),.base (.forbidden [(1,36),(3,72),(0,257),(2,514)]),.base (.forbidden [(2,36),(0,72),(1,257),(3,514)]),.base (.forbidden [(2,36),(1,72),(3,257),(0,514)]),.base (.forbidden [(0,36),(1,72),(3,257),(2,528)]),.base (.forbidden [(0,36),(3,72),(1,257),(2,528)]),.base (.forbidden [(1,36),(0,72),(2,257),(3,528)])]
private theorem ok9384 : sourceBatch canon pool i pins db 9384 t9384=true := by decide +kernel
theorem src9392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9392 := sourceExtend h (src9384 h) ok9384
private def t9392 : Array Src := #[.base (.forbidden [(1,36),(2,72),(3,257),(0,528)]),.base (.forbidden [(2,36),(1,72),(3,257),(0,528)]),.base (.forbidden [(2,36),(3,72),(0,257),(1,528)]),.base (.forbidden [(3,36),(0,72),(1,257),(2,528)]),.base (.forbidden [(3,36),(1,72),(0,257),(2,528)]),.base (.forbidden [(3,36),(1,72),(2,257),(0,528)]),.base (.forbidden [(0,36),(2,72),(3,258),(1,513)]),.base (.forbidden [(1,36),(0,72),(3,258),(2,513)])]
private theorem ok9392 : sourceBatch canon pool i pins db 9392 t9392=true := by decide +kernel
theorem src9400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9400 := sourceExtend h (src9392 h) ok9392
private def t9400 : Array Src := #[.base (.forbidden [(1,36),(2,72),(3,258),(0,513)]),.base (.forbidden [(1,36),(3,72),(0,258),(2,513)]),.base (.forbidden [(1,36),(3,72),(2,258),(0,513)]),.base (.forbidden [(2,36),(1,72),(0,258),(3,513)]),.base (.forbidden [(0,36),(3,72),(1,258),(2,528)]),.base (.forbidden [(2,36),(0,72),(3,258),(1,528)]),.base (.forbidden [(2,36),(1,72),(3,258),(0,528)]),.base (.forbidden [(2,36),(3,72),(0,258),(1,528)])]
private theorem ok9400 : sourceBatch canon pool i pins db 9400 t9400=true := by decide +kernel
theorem src9408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9408 := sourceExtend h (src9400 h) ok9400
end FiveSorted
