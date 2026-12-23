import FQSixPin3Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.sameBlock 1 3 192),.base (.sameBlock 1 3 260),.base (.sameBlock 1 3 384),.base (.twoTriples 1 3 37 73),.base (.sameBlock 2 3 129),.base (.sameBlock 2 3 130),.base (.sameBlock 2 3 132),.base (.sameBlock 2 3 136)]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.sameBlock 2 3 192),.base (.sameBlock 2 3 384),.base (.sameBlock 2 3 528),.base (.twoTriples 2 3 37 73),.base (.twoTriples 2 3 73 70),.base (.forbidden [(0,320),(1,160),(3,19)]),.base (.forbidden [(0,28),(1,514),(2,129)]),.base (.forbidden [(1,514),(2,129),(3,28)])]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.forbidden [(1,28),(2,129),(3,544)]),.base (.forbidden [(0,513),(1,28),(2,130)]),.base (.forbidden [(0,513),(2,130),(3,28)]),.base (.forbidden [(0,28),(2,130),(3,544)]),.base (.forbidden [(0,192),(1,28),(3,544)]),.base (.forbidden [(0,513),(2,258),(3,28)]),.base (.forbidden [(0,513),(2,288),(3,28)]),.base (.forbidden [(0,288),(1,514),(3,28)])]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.forbidden [(0,513),(1,28),(2,384)]),.base (.forbidden [(0,513),(1,28),(3,384)]),.base (.forbidden [(0,513),(1,384),(3,28)]),.base (.forbidden [(0,513),(2,384),(3,28)]),.base (.forbidden [(0,28),(1,514),(2,384)]),.base (.forbidden [(0,28),(1,514),(3,384)]),.base (.forbidden [(0,28),(1,384),(3,544)]),.base (.forbidden [(1,37),(2,130),(3,80)])]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.forbidden [(1,514),(2,37),(3,80)]),.base (.forbidden [(1,37),(2,130),(3,264)]),.base (.forbidden [(1,37),(2,130),(3,272)]),.base (.forbidden [(1,37),(2,528),(3,130)]),.base (.forbidden [(0,192),(1,514),(2,37)]),.base (.forbidden [(1,514),(2,37),(3,192)]),.base (.forbidden [(0,192),(1,37),(2,528)]),.base (.forbidden [(1,37),(2,528),(3,192)])]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.forbidden [(1,37),(2,528),(3,258)]),.base (.forbidden [(0,272),(1,514),(2,37)]),.base (.forbidden [(1,514),(2,37),(3,384)]),.base (.forbidden [(0,384),(1,37),(2,528)]),.base (.forbidden [(1,37),(2,528),(3,384)]),.base (.forbidden [(0,80),(1,257),(2,42)]),.base (.forbidden [(0,42),(1,257),(2,528)]),.base (.forbidden [(0,513),(1,48),(3,384)])]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.forbidden [(0,48),(1,514),(3,384)]),.base (.forbidden [(0,70),(2,129),(3,544)]),.base (.forbidden [(0,513),(2,136),(3,70)]),.base (.forbidden [(0,70),(2,528),(3,136)]),.base (.forbidden [(0,70),(2,136),(3,544)]),.base (.forbidden [(0,70),(1,257),(2,528)]),.base (.forbidden [(0,513),(1,264),(3,70)]),.base (.forbidden [(0,70),(1,264),(2,528)])]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.forbidden [(0,264),(2,528),(3,70)]),.base (.forbidden [(0,272),(2,70),(3,544)]),.base (.forbidden [(0,513),(2,288),(3,70)]),.base (.forbidden [(0,288),(2,528),(3,70)]),.base (.forbidden [(0,513),(1,384),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,384)]),.base (.forbidden [(0,513),(1,384),(3,70)]),.base (.forbidden [(0,513),(2,384),(3,70)])]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FQSixPin3
