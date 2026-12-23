import FQSixPin10Src8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t576 : Array Src := #[.base (.forbidden [(0,70),(1,264),(2,640)]),.base (.forbidden [(0,264),(1,70),(2,640)]),.base (.forbidden [(0,513),(1,70),(2,272)]),.base (.forbidden [(0,513),(2,272),(3,70)]),.base (.forbidden [(0,272),(1,70),(2,640)]),.base (.forbidden [(0,272),(2,640),(3,70)]),.base (.forbidden [(0,513),(2,288),(3,70)]),.base (.forbidden [(0,288),(1,528),(2,70)])]
private theorem ok576 : sourceBatch canon pool i pins db 576 t576=true := by decide +kernel
theorem src584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 584 := sourceExtend h (src576 h) ok576
private def t584 : Array Src := #[.base (.forbidden [(0,288),(1,528),(3,70)]),.base (.forbidden [(0,70),(1,288),(2,640)]),.base (.forbidden [(0,288),(1,70),(2,640)]),.base (.forbidden [(0,384),(1,528),(2,70)]),.base (.forbidden [(0,384),(1,528),(3,70)]),.base (.forbidden [(0,130),(1,528),(2,73)]),.base (.forbidden [(1,528),(2,73),(3,130)]),.base (.forbidden [(0,130),(1,528),(3,73)])]
private theorem ok584 : sourceBatch canon pool i pins db 584 t584=true := by decide +kernel
theorem src592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 592 := sourceExtend h (src584 h) ok584
private def t592 : Array Src := #[.base (.forbidden [(0,130),(1,73),(3,768)]),.base (.forbidden [(1,130),(2,73),(3,768)]),.base (.forbidden [(0,132),(1,258),(2,73)]),.base (.forbidden [(1,258),(2,73),(3,132)]),.base (.forbidden [(0,132),(1,288),(2,73)]),.base (.forbidden [(1,288),(2,73),(3,132)]),.base (.forbidden [(1,528),(2,73),(3,132)]),.base (.forbidden [(0,132),(1,73),(3,768)])]
private theorem ok592 : sourceBatch canon pool i pins db 592 t592=true := by decide +kernel
theorem src600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 600 := sourceExtend h (src592 h) ok592
private def t600 : Array Src := #[.base (.forbidden [(1,132),(2,73),(3,768)]),.base (.forbidden [(0,144),(1,73),(3,768)]),.base (.forbidden [(0,144),(2,73),(3,768)]),.base (.forbidden [(0,160),(1,528),(2,73)]),.base (.forbidden [(1,528),(2,73),(3,160)]),.base (.forbidden [(0,160),(1,73),(3,768)]),.base (.forbidden [(1,160),(2,73),(3,768)]),.base (.forbidden [(0,258),(1,528),(3,73)])]
private theorem ok600 : sourceBatch canon pool i pins db 600 t600=true := by decide +kernel
theorem src608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 608 := sourceExtend h (src600 h) ok600
private def t608 : Array Src := #[.base (.forbidden [(1,528),(2,258),(3,73)]),.base (.forbidden [(0,258),(1,73),(2,640)]),.base (.forbidden [(1,258),(2,640),(3,73)]),.base (.forbidden [(1,528),(2,260),(3,73)]),.base (.forbidden [(0,260),(1,73),(2,640)]),.base (.forbidden [(1,260),(2,640),(3,73)]),.base (.forbidden [(0,272),(1,73),(2,640)]),.base (.forbidden [(1,528),(2,288),(3,73)])]
private theorem ok608 : sourceBatch canon pool i pins db 608 t608=true := by decide +kernel
theorem src616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 616 := sourceExtend h (src608 h) ok608
private def t616 : Array Src := #[.base (.forbidden [(0,288),(1,73),(2,640)]),.base (.forbidden [(0,384),(1,528),(2,73)]),.base (.forbidden [(0,80),(1,129),(3,768)]),.base (.forbidden [(1,129),(2,80),(3,768)]),.base (.forbidden [(1,130),(2,264),(3,80)]),.base (.forbidden [(0,80),(1,130),(3,768)]),.base (.forbidden [(0,130),(2,80),(3,768)]),.base (.forbidden [(1,130),(2,80),(3,768)])]
private theorem ok616 : sourceBatch canon pool i pins db 616 t616=true := by decide +kernel
theorem src624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 624 := sourceExtend h (src616 h) ok616
private def t624 : Array Src := #[.base (.forbidden [(0,513),(1,132),(2,80)]),.base (.forbidden [(0,513),(2,80),(3,132)]),.base (.forbidden [(0,513),(1,132),(3,80)]),.base (.forbidden [(0,80),(1,132),(3,768)]),.base (.forbidden [(0,132),(2,80),(3,768)]),.base (.forbidden [(0,258),(2,80),(3,136)]),.base (.forbidden [(1,258),(2,80),(3,136)]),.base (.forbidden [(0,80),(1,136),(3,768)])]
private theorem ok624 : sourceBatch canon pool i pins db 624 t624=true := by decide +kernel
theorem src632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 632 := sourceExtend h (src624 h) ok624
private def t632 : Array Src := #[.base (.forbidden [(0,136),(2,80),(3,768)]),.base (.forbidden [(1,136),(2,80),(3,768)]),.base (.forbidden [(0,80),(1,257),(2,640)]),.base (.forbidden [(1,257),(2,640),(3,80)]),.base (.forbidden [(0,80),(1,258),(2,640)]),.base (.forbidden [(0,258),(2,640),(3,80)]),.base (.forbidden [(1,258),(2,640),(3,80)]),.base (.forbidden [(0,513),(1,260),(3,80)])]
private theorem ok632 : sourceBatch canon pool i pins db 632 t632=true := by decide +kernel
theorem src640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 640 := sourceExtend h (src632 h) ok632
end FQSixPin10
