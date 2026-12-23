import FQSixPin7Src11

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t768 : Array Src := #[.base (.forbidden [(0,80),(1,257),(2,640)]),.base (.forbidden [(1,257),(2,640),(3,80)]),.base (.forbidden [(0,258),(1,80),(2,640)]),.base (.forbidden [(0,258),(2,640),(3,80)]),.base (.forbidden [(0,513),(1,80),(2,260)]),.base (.forbidden [(0,513),(1,260),(2,80)]),.base (.forbidden [(0,513),(1,260),(3,80)]),.base (.forbidden [(0,513),(2,260),(3,80)])]
private theorem ok768 : sourceBatch canon pool i pins db 768 t768=true := by decide +kernel
theorem src776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 776 := sourceExtend h (src768 h) ok768
private def t776 : Array Src := #[.base (.forbidden [(0,80),(1,260),(2,640)]),.base (.forbidden [(0,260),(1,80),(2,640)]),.base (.forbidden [(0,260),(2,640),(3,80)]),.base (.forbidden [(0,80),(1,514),(2,264)]),.base (.forbidden [(0,264),(1,514),(2,80)]),.base (.forbidden [(0,264),(1,514),(3,80)]),.base (.forbidden [(1,514),(2,264),(3,80)]),.base (.forbidden [(0,80),(1,264),(2,640)])]
private theorem ok776 : sourceBatch canon pool i pins db 776 t776=true := by decide +kernel
theorem src784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 784 := sourceExtend h (src776 h) ok776
private def t784 : Array Src := #[.base (.forbidden [(0,264),(1,80),(2,640)]),.base (.forbidden [(1,264),(2,640),(3,80)]),.base (.forbidden [(0,513),(1,384),(2,80)]),.base (.forbidden [(0,513),(1,384),(3,80)]),.base (.forbidden [(0,384),(1,514),(2,80)]),.base (.forbidden [(0,384),(1,514),(3,80)]),.base (.forbidden [(0,96),(1,514),(3,129)]),.base (.forbidden [(1,514),(2,96),(3,129)])]
private theorem ok784 : sourceBatch canon pool i pins db 784 t784=true := by decide +kernel
theorem src792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 792 := sourceExtend h (src784 h) ok784
private def t792 : Array Src := #[.base (.forbidden [(0,96),(1,129),(3,768)]),.base (.forbidden [(1,129),(2,96),(3,768)]),.base (.forbidden [(0,513),(1,96),(3,130)]),.base (.forbidden [(0,513),(2,96),(3,130)]),.base (.forbidden [(0,130),(1,96),(3,768)]),.base (.forbidden [(0,130),(2,96),(3,768)]),.base (.forbidden [(1,96),(2,264),(3,132)]),.base (.forbidden [(0,264),(2,96),(3,132)])]
private theorem ok792 : sourceBatch canon pool i pins db 792 t792=true := by decide +kernel
theorem src800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 800 := sourceExtend h (src792 h) ok792
private def t800 : Array Src := #[.base (.forbidden [(1,264),(2,96),(3,132)]),.base (.forbidden [(0,132),(2,264),(3,96)]),.base (.forbidden [(1,132),(2,264),(3,96)]),.base (.forbidden [(0,96),(1,132),(3,768)]),.base (.forbidden [(0,132),(1,96),(3,768)]),.base (.forbidden [(0,132),(2,96),(3,768)]),.base (.forbidden [(1,132),(2,96),(3,768)]),.base (.forbidden [(0,260),(2,96),(3,136)])]
private theorem ok800 : sourceBatch canon pool i pins db 800 t800=true := by decide +kernel
theorem src808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 808 := sourceExtend h (src800 h) ok800
private def t808 : Array Src := #[.base (.forbidden [(1,260),(2,96),(3,136)]),.base (.forbidden [(0,136),(2,260),(3,96)]),.base (.forbidden [(1,136),(2,260),(3,96)]),.base (.forbidden [(0,96),(1,136),(3,768)]),.base (.forbidden [(0,136),(1,96),(3,768)]),.base (.forbidden [(0,136),(2,96),(3,768)]),.base (.forbidden [(1,136),(2,96),(3,768)]),.base (.forbidden [(0,96),(1,514),(2,257)])]
private theorem ok808 : sourceBatch canon pool i pins db 808 t808=true := by decide +kernel
theorem src816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 816 := sourceExtend h (src808 h) ok808
private def t816 : Array Src := #[.base (.forbidden [(1,514),(2,257),(3,96)]),.base (.forbidden [(0,96),(1,257),(2,640)]),.base (.forbidden [(1,257),(2,640),(3,96)]),.base (.forbidden [(0,513),(1,96),(2,258)]),.base (.forbidden [(0,513),(2,258),(3,96)]),.base (.forbidden [(0,258),(1,96),(2,640)]),.base (.forbidden [(0,258),(2,640),(3,96)]),.base (.forbidden [(0,96),(1,260),(2,640)])]
private theorem ok816 : sourceBatch canon pool i pins db 816 t816=true := by decide +kernel
theorem src824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 824 := sourceExtend h (src816 h) ok816
private def t824 : Array Src := #[.base (.forbidden [(0,260),(1,96),(2,640)]),.base (.forbidden [(0,260),(2,640),(3,96)]),.base (.forbidden [(1,260),(2,640),(3,96)]),.base (.forbidden [(0,96),(1,264),(2,640)]),.base (.forbidden [(0,264),(1,96),(2,640)]),.base (.forbidden [(0,264),(2,640),(3,96)]),.base (.forbidden [(1,264),(2,640),(3,96)]),.base (.forbidden [(0,513),(1,384),(2,96)])]
private theorem ok824 : sourceBatch canon pool i pins db 824 t824=true := by decide +kernel
theorem src832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 832 := sourceExtend h (src824 h) ok824
end FQSixPin7
