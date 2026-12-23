import FQSixPin10Src10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t704 : Array Src := #[.base (.forbidden [(1,528),(2,264),(3,130)]),.base (.forbidden [(0,513),(1,130),(2,288)]),.base (.forbidden [(0,513),(1,288),(3,130)]),.base (.forbidden [(0,513),(2,288),(3,130)]),.base (.forbidden [(0,130),(1,528),(2,288)]),.base (.forbidden [(0,288),(1,528),(3,130)]),.base (.forbidden [(0,513),(1,130),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,130)])]
private theorem ok704 : sourceBatch canon pool i pins db 704 t704=true := by decide +kernel
theorem src712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 712 := sourceExtend h (src704 h) ok704
private def t712 : Array Src := #[.base (.forbidden [(0,513),(2,320),(3,130)]),.base (.forbidden [(0,130),(1,528),(2,320)]),.base (.forbidden [(0,320),(1,528),(3,130)]),.base (.forbidden [(0,132),(1,528),(2,257)]),.base (.forbidden [(1,528),(2,257),(3,132)]),.base (.forbidden [(0,132),(1,528),(2,258)]),.base (.forbidden [(0,258),(1,528),(3,132)]),.base (.forbidden [(1,528),(2,258),(3,132)])]
private theorem ok712 : sourceBatch canon pool i pins db 712 t712=true := by decide +kernel
theorem src720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 720 := sourceExtend h (src712 h) ok712
private def t720 : Array Src := #[.base (.forbidden [(0,513),(1,132),(2,272)]),.base (.forbidden [(0,513),(2,272),(3,132)]),.base (.forbidden [(0,132),(1,528),(2,288)]),.base (.forbidden [(0,288),(1,528),(3,132)]),.base (.forbidden [(1,528),(2,288),(3,132)]),.base (.forbidden [(0,513),(1,132),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,132)]),.base (.forbidden [(0,513),(2,320),(3,132)])]
private theorem ok720 : sourceBatch canon pool i pins db 720 t720=true := by decide +kernel
theorem src728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 728 := sourceExtend h (src720 h) ok720
private def t728 : Array Src := #[.base (.forbidden [(0,132),(1,528),(2,320)]),.base (.forbidden [(0,320),(1,528),(3,132)]),.base (.forbidden [(0,136),(1,528),(2,257)]),.base (.forbidden [(1,528),(2,257),(3,136)]),.base (.forbidden [(0,258),(1,528),(3,136)]),.base (.forbidden [(1,528),(2,258),(3,136)]),.base (.forbidden [(0,513),(1,136),(2,272)]),.base (.forbidden [(0,513),(2,272),(3,136)])]
private theorem ok728 : sourceBatch canon pool i pins db 728 t728=true := by decide +kernel
theorem src736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 736 := sourceExtend h (src728 h) ok728
private def t736 : Array Src := #[.base (.forbidden [(0,513),(1,136),(2,288)]),.base (.forbidden [(0,513),(1,288),(3,136)]),.base (.forbidden [(0,513),(2,288),(3,136)]),.base (.forbidden [(0,136),(1,528),(2,288)]),.base (.forbidden [(0,288),(1,528),(3,136)]),.base (.forbidden [(0,136),(1,528),(2,320)]),.base (.forbidden [(0,320),(1,528),(3,136)]),.base (.forbidden [(1,528),(2,320),(3,136)])]
private theorem ok736 : sourceBatch canon pool i pins db 736 t736=true := by decide +kernel
theorem src744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 744 := sourceExtend h (src736 h) ok736
private def t744 : Array Src := #[.base (.forbidden [(0,513),(1,260),(3,144)]),.base (.forbidden [(0,513),(2,260),(3,144)]),.base (.forbidden [(0,513),(1,264),(3,144)]),.base (.forbidden [(0,513),(2,264),(3,144)]),.base (.forbidden [(0,513),(1,288),(3,144)]),.base (.forbidden [(0,513),(2,288),(3,144)]),.base (.forbidden [(0,513),(1,320),(3,144)]),.base (.forbidden [(0,513),(2,320),(3,144)])]
private theorem ok744 : sourceBatch canon pool i pins db 744 t744=true := by decide +kernel
theorem src752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 752 := sourceExtend h (src744 h) ok744
private def t752 : Array Src := #[.base (.forbidden [(0,160),(1,528),(2,257)]),.base (.forbidden [(1,528),(2,257),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,258)]),.base (.forbidden [(0,513),(1,258),(3,160)]),.base (.forbidden [(0,513),(2,258),(3,160)]),.base (.forbidden [(0,160),(1,528),(2,258)]),.base (.forbidden [(0,258),(1,528),(3,160)]),.base (.forbidden [(0,160),(1,528),(2,260)])]
private theorem ok752 : sourceBatch canon pool i pins db 752 t752=true := by decide +kernel
theorem src760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 760 := sourceExtend h (src752 h) ok752
private def t760 : Array Src := #[.base (.forbidden [(1,528),(2,260),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,264)]),.base (.forbidden [(0,513),(1,264),(3,160)]),.base (.forbidden [(0,513),(2,264),(3,160)]),.base (.forbidden [(0,160),(1,528),(2,264)]),.base (.forbidden [(0,264),(1,528),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,272)]),.base (.forbidden [(0,513),(2,272),(3,160)])]
private theorem ok760 : sourceBatch canon pool i pins db 760 t760=true := by decide +kernel
theorem src768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 768 := sourceExtend h (src760 h) ok760
end FQSixPin10
