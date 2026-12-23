import FQSixPin1Src4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t320 : Array Src := #[.base (.forbidden [(0,132),(1,514),(2,288)]),.base (.forbidden [(0,288),(1,514),(3,132)]),.base (.forbidden [(1,514),(2,288),(3,132)]),.base (.forbidden [(0,132),(1,288),(3,528)]),.base (.forbidden [(1,132),(2,288),(3,528)]),.base (.forbidden [(0,513),(1,132),(2,320)]),.base (.forbidden [(0,513),(1,132),(3,320)]),.base (.forbidden [(0,513),(1,320),(3,132)])]
private theorem ok320 : sourceBatch canon pool i pins db 320 t320=true := by decide +kernel
theorem src328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 328 := sourceExtend h (src320 h) ok320
private def t328 : Array Src := #[.base (.forbidden [(0,513),(2,320),(3,132)]),.base (.forbidden [(0,132),(1,320),(3,528)]),.base (.forbidden [(0,132),(2,320),(3,528)]),.base (.forbidden [(0,320),(1,132),(3,528)]),.base (.forbidden [(0,136),(2,257),(3,528)]),.base (.forbidden [(1,136),(2,257),(3,528)]),.base (.forbidden [(0,136),(2,258),(3,528)]),.base (.forbidden [(1,136),(2,258),(3,528)])]
private theorem ok328 : sourceBatch canon pool i pins db 328 t328=true := by decide +kernel
theorem src336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 336 := sourceExtend h (src328 h) ok328
private def t336 : Array Src := #[.base (.forbidden [(0,258),(2,136),(3,528)]),.base (.forbidden [(0,513),(1,136),(2,272)]),.base (.forbidden [(0,513),(2,272),(3,136)]),.base (.forbidden [(0,136),(1,514),(2,272)]),.base (.forbidden [(0,272),(1,514),(2,136)]),.base (.forbidden [(0,272),(1,514),(3,136)]),.base (.forbidden [(0,513),(1,136),(2,288)]),.base (.forbidden [(0,513),(1,288),(2,136)])]
private theorem ok336 : sourceBatch canon pool i pins db 336 t336=true := by decide +kernel
theorem src344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 344 := sourceExtend h (src336 h) ok336
private def t344 : Array Src := #[.base (.forbidden [(0,513),(2,136),(3,288)]),.base (.forbidden [(0,513),(2,288),(3,136)]),.base (.forbidden [(0,136),(1,288),(2,516)]),.base (.forbidden [(0,136),(2,516),(3,288)]),.base (.forbidden [(0,288),(2,516),(3,136)]),.base (.forbidden [(0,136),(2,288),(3,528)]),.base (.forbidden [(0,288),(2,136),(3,528)]),.base (.forbidden [(0,136),(1,514),(2,320)])]
private theorem ok344 : sourceBatch canon pool i pins db 344 t344=true := by decide +kernel
theorem src352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 352 := sourceExtend h (src344 h) ok344
private def t352 : Array Src := #[.base (.forbidden [(0,136),(1,514),(3,320)]),.base (.forbidden [(0,320),(1,514),(2,136)]),.base (.forbidden [(1,514),(2,136),(3,320)]),.base (.forbidden [(0,320),(1,514),(3,136)]),.base (.forbidden [(1,514),(2,320),(3,136)]),.base (.forbidden [(0,136),(1,320),(2,516)]),.base (.forbidden [(0,320),(1,136),(2,516)]),.base (.forbidden [(1,136),(2,516),(3,320)])]
private theorem ok352 : sourceBatch canon pool i pins db 352 t352=true := by decide +kernel
theorem src360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 360 := sourceExtend h (src352 h) ok352
private def t360 : Array Src := #[.base (.forbidden [(1,320),(2,516),(3,136)]),.base (.forbidden [(1,136),(2,320),(3,528)]),.base (.forbidden [(1,320),(2,136),(3,528)]),.base (.forbidden [(1,144),(2,516),(3,257)]),.base (.forbidden [(0,144),(2,516),(3,258)]),.base (.forbidden [(0,513),(1,144),(3,260)]),.base (.forbidden [(0,144),(1,514),(3,260)]),.base (.forbidden [(0,513),(1,144),(2,264)])]
private theorem ok360 : sourceBatch canon pool i pins db 360 t360=true := by decide +kernel
theorem src368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 368 := sourceExtend h (src360 h) ok360
private def t368 : Array Src := #[.base (.forbidden [(0,513),(1,144),(3,264)]),.base (.forbidden [(0,513),(2,144),(3,264)]),.base (.forbidden [(0,144),(1,514),(2,264)]),.base (.forbidden [(0,144),(1,514),(3,264)]),.base (.forbidden [(0,513),(1,144),(2,288)]),.base (.forbidden [(0,513),(1,144),(3,288)]),.base (.forbidden [(0,513),(1,288),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,288)])]
private theorem ok368 : sourceBatch canon pool i pins db 368 t368=true := by decide +kernel
theorem src376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 376 := sourceExtend h (src368 h) ok368
private def t376 : Array Src := #[.base (.forbidden [(0,144),(1,514),(2,288)]),.base (.forbidden [(0,144),(1,514),(3,288)]),.base (.forbidden [(0,513),(1,144),(2,320)]),.base (.forbidden [(0,513),(1,144),(3,320)]),.base (.forbidden [(0,513),(1,320),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,320)]),.base (.forbidden [(0,144),(1,514),(2,320)]),.base (.forbidden [(0,144),(1,514),(3,320)])]
private theorem ok376 : sourceBatch canon pool i pins db 376 t376=true := by decide +kernel
theorem src384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 384 := sourceExtend h (src376 h) ok376
end FQSixPin1
