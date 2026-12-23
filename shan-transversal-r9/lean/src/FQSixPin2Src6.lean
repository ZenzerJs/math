import FQSixPin2Src5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t384 : Array Src := #[.base (.forbidden [(0,513),(2,272),(3,42)]),.base (.forbidden [(0,42),(1,272),(2,516)]),.base (.forbidden [(0,42),(2,516),(3,272)]),.base (.forbidden [(0,272),(2,516),(3,42)]),.base (.forbidden [(0,42),(2,272),(3,640)]),.base (.forbidden [(0,272),(2,42),(3,640)]),.base (.forbidden [(0,513),(1,320),(2,42)]),.base (.forbidden [(0,513),(2,42),(3,320)])]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 392 := sourceExtend h (src384 h) ok384
private def t392 : Array Src := #[.base (.forbidden [(0,513),(2,320),(3,42)]),.base (.forbidden [(0,42),(1,320),(2,516)]),.base (.forbidden [(0,42),(2,516),(3,320)]),.base (.forbidden [(0,42),(2,320),(3,640)]),.base (.forbidden [(0,320),(2,42),(3,640)]),.base (.forbidden [(0,513),(1,384),(2,42)]),.base (.forbidden [(0,513),(1,384),(3,42)]),.base (.forbidden [(0,513),(2,384),(3,42)])]
private theorem ok392 : sourceBatch canon pool i pins db 392 t392=true := by decide +kernel
theorem src400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 400 := sourceExtend h (src392 h) ok392
private def t400 : Array Src := #[.base (.forbidden [(0,384),(2,516),(3,42)]),.base (.forbidden [(0,70),(2,129),(3,48)]),.base (.forbidden [(0,48),(1,257),(3,70)]),.base (.forbidden [(0,513),(1,48),(3,70)]),.base (.forbidden [(0,513),(2,48),(3,70)]),.base (.forbidden [(0,70),(1,48),(3,640)]),.base (.forbidden [(0,48),(1,73),(2,130)]),.base (.forbidden [(0,48),(2,130),(3,73)])]
private theorem ok400 : sourceBatch canon pool i pins db 400 t400=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src400 h) ok400
private def t408 : Array Src := #[.base (.forbidden [(1,48),(2,130),(3,73)]),.base (.forbidden [(1,73),(2,130),(3,48)]),.base (.forbidden [(0,48),(1,514),(2,73)]),.base (.forbidden [(1,514),(2,48),(3,73)]),.base (.forbidden [(1,514),(2,73),(3,48)]),.base (.forbidden [(0,48),(1,73),(2,516)]),.base (.forbidden [(1,73),(2,516),(3,48)]),.base (.forbidden [(1,73),(2,48),(3,640)])]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 416 := sourceExtend h (src408 h) ok408
private def t416 : Array Src := #[.base (.forbidden [(0,48),(1,129),(3,264)]),.base (.forbidden [(0,48),(2,129),(3,264)]),.base (.forbidden [(0,264),(1,129),(3,48)]),.base (.forbidden [(0,264),(2,129),(3,48)]),.base (.forbidden [(0,48),(1,260),(2,130)]),.base (.forbidden [(0,260),(1,48),(2,130)]),.base (.forbidden [(1,48),(2,130),(3,260)]),.base (.forbidden [(0,260),(2,130),(3,48)])]
private theorem ok416 : sourceBatch canon pool i pins db 416 t416=true := by decide +kernel
theorem src424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 424 := sourceExtend h (src416 h) ok416
private def t424 : Array Src := #[.base (.forbidden [(1,260),(2,130),(3,48)]),.base (.forbidden [(0,130),(1,48),(2,516)]),.base (.forbidden [(0,130),(2,516),(3,48)]),.base (.forbidden [(0,132),(1,514),(2,48)]),.base (.forbidden [(0,132),(1,514),(3,48)]),.base (.forbidden [(0,48),(1,136),(3,257)]),.base (.forbidden [(0,48),(2,136),(3,257)]),.base (.forbidden [(0,136),(1,48),(3,257)])]
private theorem ok424 : sourceBatch canon pool i pins db 424 t424=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src424 h) ok424
private def t432 : Array Src := #[.base (.forbidden [(1,136),(2,48),(3,257)]),.base (.forbidden [(0,136),(1,257),(3,48)]),.base (.forbidden [(0,136),(2,257),(3,48)]),.base (.forbidden [(0,513),(1,48),(2,136)]),.base (.forbidden [(0,513),(1,136),(2,48)]),.base (.forbidden [(0,513),(1,136),(3,48)]),.base (.forbidden [(0,513),(2,136),(3,48)]),.base (.forbidden [(0,48),(2,257),(3,640)])]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 440 := sourceExtend h (src432 h) ok432
private def t440 : Array Src := #[.base (.forbidden [(1,48),(2,257),(3,640)]),.base (.forbidden [(1,257),(2,48),(3,640)]),.base (.forbidden [(0,48),(2,516),(3,258)]),.base (.forbidden [(0,258),(1,48),(2,516)]),.base (.forbidden [(1,48),(2,516),(3,258)]),.base (.forbidden [(0,258),(2,516),(3,48)]),.base (.forbidden [(0,258),(2,48),(3,640)]),.base (.forbidden [(0,48),(1,514),(3,260)])]
private theorem ok440 : sourceBatch canon pool i pins db 440 t440=true := by decide +kernel
theorem src448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 448 := sourceExtend h (src440 h) ok440
end FQSixPin2
