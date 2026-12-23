import FQSixPin6Src5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin6
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t384 : Array Src := #[.base (.forbidden [(1,132),(2,544),(3,73)]),.base (.forbidden [(0,160),(2,73),(3,258)]),.base (.forbidden [(0,258),(1,73),(2,544)]),.base (.forbidden [(1,73),(2,544),(3,258)]),.base (.forbidden [(1,514),(2,73),(3,260)]),.base (.forbidden [(0,260),(1,514),(3,73)]),.base (.forbidden [(1,514),(2,260),(3,73)]),.base (.forbidden [(0,260),(1,73),(2,544)])]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 392 := sourceExtend h (src384 h) ok384
private def t392 : Array Src := #[.base (.forbidden [(1,73),(2,544),(3,260)]),.base (.forbidden [(0,272),(1,514),(2,73)]),.base (.forbidden [(1,514),(2,73),(3,272)]),.base (.forbidden [(0,272),(1,73),(2,544)]),.base (.forbidden [(1,73),(2,544),(3,272)]),.base (.forbidden [(1,272),(2,73),(3,640)]),.base (.forbidden [(0,288),(1,514),(2,73)]),.base (.forbidden [(0,288),(1,514),(3,73)])]
private theorem ok392 : sourceBatch canon pool i pins db 392 t392=true := by decide +kernel
theorem src400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 400 := sourceExtend h (src392 h) ok392
private def t400 : Array Src := #[.base (.forbidden [(0,288),(1,73),(3,640)]),.base (.forbidden [(0,384),(1,514),(2,73)]),.base (.forbidden [(0,384),(1,514),(3,73)]),.base (.forbidden [(1,514),(2,384),(3,73)]),.base (.forbidden [(0,384),(1,73),(2,544)]),.base (.forbidden [(1,384),(2,544),(3,73)]),.base (.forbidden [(0,80),(1,129),(3,260)]),.base (.forbidden [(0,130),(1,80),(3,264)])]
private theorem ok400 : sourceBatch canon pool i pins db 400 t400=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src400 h) ok400
private def t408 : Array Src := #[.base (.forbidden [(0,132),(1,80),(3,257)]),.base (.forbidden [(0,132),(2,80),(3,257)]),.base (.forbidden [(0,132),(1,257),(3,80)]),.base (.forbidden [(0,513),(1,80),(2,132)]),.base (.forbidden [(0,513),(1,132),(2,80)]),.base (.forbidden [(0,513),(2,132),(3,80)]),.base (.forbidden [(0,80),(1,136),(3,258)]),.base (.forbidden [(0,80),(2,136),(3,258)])]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 416 := sourceExtend h (src408 h) ok408
private def t416 : Array Src := #[.base (.forbidden [(0,136),(1,80),(2,258)]),.base (.forbidden [(1,80),(2,136),(3,258)]),.base (.forbidden [(1,136),(2,80),(3,258)]),.base (.forbidden [(1,136),(2,258),(3,80)]),.base (.forbidden [(0,80),(1,514),(2,136)]),.base (.forbidden [(0,136),(1,514),(2,80)]),.base (.forbidden [(0,136),(1,514),(3,80)]),.base (.forbidden [(1,514),(2,136),(3,80)])]
private theorem ok416 : sourceBatch canon pool i pins db 416 t416=true := by decide +kernel
theorem src424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 424 := sourceExtend h (src416 h) ok416
private def t424 : Array Src := #[.base (.forbidden [(0,80),(1,257),(3,640)]),.base (.forbidden [(0,80),(2,257),(3,640)]),.base (.forbidden [(1,80),(2,257),(3,640)]),.base (.forbidden [(0,80),(2,258),(3,640)]),.base (.forbidden [(1,80),(2,258),(3,640)]),.base (.forbidden [(0,513),(1,80),(2,260)]),.base (.forbidden [(0,513),(1,80),(3,260)]),.base (.forbidden [(0,513),(2,80),(3,260)])]
private theorem ok424 : sourceBatch canon pool i pins db 424 t424=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src424 h) ok424
private def t432 : Array Src := #[.base (.forbidden [(0,513),(1,260),(3,80)]),.base (.forbidden [(0,80),(1,260),(3,640)]),.base (.forbidden [(0,80),(2,260),(3,640)]),.base (.forbidden [(0,260),(1,80),(3,640)]),.base (.forbidden [(0,80),(1,514),(2,264)]),.base (.forbidden [(0,80),(1,514),(3,264)]),.base (.forbidden [(1,514),(2,80),(3,264)]),.base (.forbidden [(0,264),(1,514),(3,80)])]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 440 := sourceExtend h (src432 h) ok432
private def t440 : Array Src := #[.base (.forbidden [(1,514),(2,264),(3,80)]),.base (.forbidden [(0,80),(1,264),(3,640)]),.base (.forbidden [(0,264),(1,80),(3,640)]),.base (.forbidden [(1,80),(2,264),(3,640)]),.base (.forbidden [(0,513),(1,80),(2,384)]),.base (.forbidden [(0,513),(1,384),(2,80)]),.base (.forbidden [(0,513),(1,384),(3,80)]),.base (.forbidden [(0,513),(2,384),(3,80)])]
private theorem ok440 : sourceBatch canon pool i pins db 440 t440=true := by decide +kernel
theorem src448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 448 := sourceExtend h (src440 h) ok440
end FQSixPin6
