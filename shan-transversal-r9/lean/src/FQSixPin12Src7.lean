import FQSixPin12Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin12
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,132),(1,257),(3,42)]),.base (.forbidden [(0,528),(1,132),(2,42)]),.base (.forbidden [(0,528),(2,42),(3,132)]),.base (.forbidden [(0,528),(1,132),(3,42)]),.base (.forbidden [(0,42),(1,132),(3,768)]),.base (.forbidden [(0,132),(2,42),(3,768)]),.base (.forbidden [(0,42),(1,144),(3,768)]),.base (.forbidden [(0,528),(2,42),(3,192)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,42),(1,192),(3,768)]),.base (.forbidden [(0,192),(2,42),(3,768)]),.base (.forbidden [(0,528),(2,257),(3,42)]),.base (.forbidden [(0,42),(1,257),(2,640)]),.base (.forbidden [(0,257),(2,640),(3,42)]),.base (.forbidden [(0,528),(1,260),(2,42)]),.base (.forbidden [(0,528),(1,260),(3,42)]),.base (.forbidden [(0,528),(2,260),(3,42)])]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.forbidden [(0,42),(1,260),(2,640)]),.base (.forbidden [(0,260),(2,640),(3,42)]),.base (.forbidden [(0,42),(1,272),(2,640)]),.base (.forbidden [(1,272),(2,640),(3,42)]),.base (.forbidden [(0,528),(1,320),(3,42)]),.base (.forbidden [(0,528),(2,320),(3,42)]),.base (.forbidden [(0,42),(1,320),(2,640)]),.base (.forbidden [(0,320),(2,640),(3,42)])]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.forbidden [(0,528),(1,384),(3,42)]),.base (.forbidden [(0,70),(2,640),(3,48)]),.base (.forbidden [(1,70),(2,640),(3,48)]),.base (.forbidden [(0,70),(2,48),(3,768)]),.base (.forbidden [(1,70),(2,48),(3,768)]),.base (.forbidden [(0,73),(2,640),(3,48)]),.base (.forbidden [(1,73),(2,640),(3,48)]),.base (.forbidden [(0,132),(2,48),(3,768)])]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src472 h) ok472
private def t480 : Array Src := #[.base (.forbidden [(1,132),(2,48),(3,768)]),.base (.forbidden [(0,260),(2,640),(3,48)]),.base (.forbidden [(1,260),(2,640),(3,48)]),.base (.forbidden [(0,264),(2,640),(3,48)]),.base (.forbidden [(0,528),(1,70),(3,129)]),.base (.forbidden [(0,528),(1,129),(2,70)]),.base (.forbidden [(0,528),(2,70),(3,129)]),.base (.forbidden [(0,528),(1,129),(3,70)])]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 488 := sourceExtend h (src480 h) ok480
private def t488 : Array Src := #[.base (.forbidden [(0,70),(1,544),(3,129)]),.base (.forbidden [(0,129),(1,544),(2,70)]),.base (.forbidden [(0,129),(1,544),(3,70)]),.base (.forbidden [(0,70),(1,129),(3,768)]),.base (.forbidden [(0,129),(1,70),(3,768)]),.base (.forbidden [(0,528),(1,70),(3,136)]),.base (.forbidden [(0,528),(1,136),(2,70)]),.base (.forbidden [(0,528),(2,70),(3,136)])]
private theorem ok488 : sourceBatch canon pool i pins db 488 t488=true := by decide +kernel
theorem src496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 496 := sourceExtend h (src488 h) ok488
private def t496 : Array Src := #[.base (.forbidden [(0,528),(1,136),(3,70)]),.base (.forbidden [(0,70),(1,544),(3,136)]),.base (.forbidden [(0,136),(1,544),(2,70)]),.base (.forbidden [(0,136),(1,544),(3,70)]),.base (.forbidden [(0,70),(1,136),(3,768)]),.base (.forbidden [(0,136),(1,70),(3,768)]),.base (.forbidden [(0,70),(1,544),(3,144)]),.base (.forbidden [(0,70),(1,144),(3,768)])]
private theorem ok496 : sourceBatch canon pool i pins db 496 t496=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src496 h) ok496
private def t504 : Array Src := #[.base (.forbidden [(0,528),(1,70),(3,160)]),.base (.forbidden [(0,160),(1,70),(3,768)]),.base (.forbidden [(0,528),(1,70),(2,257)]),.base (.forbidden [(0,528),(1,257),(2,70)]),.base (.forbidden [(0,528),(1,257),(3,70)]),.base (.forbidden [(0,528),(2,257),(3,70)]),.base (.forbidden [(0,70),(1,544),(2,257)]),.base (.forbidden [(0,257),(1,544),(2,70)])]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 512 := sourceExtend h (src504 h) ok504
end FQSixPin12
