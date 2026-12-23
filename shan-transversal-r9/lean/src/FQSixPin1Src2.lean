import FQSixPin1Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.twoTriples 1 3 73 42),.base (.sameBlock 2 3 129),.base (.sameBlock 2 3 257),.base (.sameBlock 2 3 258),.base (.sameBlock 2 3 384),.base (.twoTriples 2 3 19 73),.base (.forbidden [(0,513),(1,28),(2,160)]),.base (.forbidden [(0,28),(1,514),(2,160)])]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.forbidden [(0,513),(1,28),(3,384)]),.base (.forbidden [(0,28),(1,514),(3,384)]),.base (.forbidden [(1,80),(2,258),(3,37)]),.base (.forbidden [(1,37),(2,272),(3,130)]),.base (.forbidden [(0,130),(1,37),(3,528)]),.base (.forbidden [(1,37),(2,130),(3,528)]),.base (.forbidden [(1,514),(2,136),(3,37)]),.base (.forbidden [(1,37),(2,136),(3,528)])]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.forbidden [(1,37),(2,192),(3,528)]),.base (.forbidden [(1,37),(2,258),(3,528)]),.base (.forbidden [(1,514),(2,264),(3,37)]),.base (.forbidden [(1,37),(2,264),(3,528)]),.base (.forbidden [(1,514),(2,272),(3,37)]),.base (.forbidden [(0,320),(1,514),(3,37)]),.base (.forbidden [(0,384),(1,514),(3,37)]),.base (.forbidden [(0,384),(1,37),(3,528)])]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.forbidden [(0,42),(1,129),(2,272)]),.base (.forbidden [(0,42),(2,516),(3,129)]),.base (.forbidden [(1,129),(2,516),(3,42)]),.base (.forbidden [(1,129),(2,42),(3,528)]),.base (.forbidden [(0,513),(1,144),(2,42)]),.base (.forbidden [(0,42),(1,144),(2,516)]),.base (.forbidden [(0,513),(2,192),(3,42)]),.base (.forbidden [(0,42),(2,192),(3,528)])]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.forbidden [(0,42),(1,257),(2,516)]),.base (.forbidden [(0,42),(2,257),(3,528)]),.base (.forbidden [(0,42),(1,260),(3,528)]),.base (.forbidden [(0,513),(2,272),(3,42)]),.base (.forbidden [(0,513),(1,384),(2,42)]),.base (.forbidden [(0,513),(2,42),(3,384)]),.base (.forbidden [(0,513),(1,384),(3,42)]),.base (.forbidden [(0,42),(1,384),(2,516)])]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.forbidden [(0,42),(2,516),(3,384)]),.base (.forbidden [(0,384),(2,516),(3,42)]),.base (.forbidden [(0,384),(2,42),(3,528)]),.base (.forbidden [(0,48),(1,129),(3,264)]),.base (.forbidden [(0,48),(2,264),(3,129)]),.base (.forbidden [(0,48),(2,516),(3,130)]),.base (.forbidden [(0,130),(1,48),(2,516)]),.base (.forbidden [(1,48),(2,516),(3,130)])]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.forbidden [(0,48),(1,514),(3,132)]),.base (.forbidden [(0,132),(1,514),(2,48)]),.base (.forbidden [(0,513),(1,48),(2,136)]),.base (.forbidden [(0,48),(2,516),(3,258)]),.base (.forbidden [(1,48),(2,516),(3,258)]),.base (.forbidden [(0,48),(1,514),(3,260)]),.base (.forbidden [(0,513),(1,48),(2,264)]),.base (.forbidden [(0,513),(1,48),(3,264)])]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.forbidden [(0,513),(1,48),(3,384)]),.base (.forbidden [(0,513),(1,384),(2,48)]),.base (.forbidden [(0,513),(2,48),(3,384)]),.base (.forbidden [(0,48),(1,514),(3,384)]),.base (.forbidden [(0,384),(1,514),(2,48)]),.base (.forbidden [(0,48),(1,384),(2,516)]),.base (.forbidden [(0,384),(1,48),(2,516)]),.base (.forbidden [(0,513),(2,136),(3,70)])]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FQSixPin1
