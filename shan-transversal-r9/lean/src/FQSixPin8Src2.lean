import FQSixPin8Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin8
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.sameBlock 1 3 258),.base (.sameBlock 1 3 260),.base (.sameBlock 1 3 264),.base (.sameBlock 1 3 384),.base (.sameBlock 1 3 528),.base (.twoTriples 1 3 42 37),.base (.sameBlock 2 3 130),.base (.sameBlock 2 3 136)]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.sameBlock 2 3 258),.base (.sameBlock 2 3 260),.base (.sameBlock 2 3 264),.base (.sameBlock 2 3 384),.base (.sameBlock 2 3 544),.base (.forbidden [(1,132),(2,544),(3,19)]),.base (.forbidden [(1,132),(2,19),(3,576)]),.base (.forbidden [(1,136),(2,544),(3,19)])]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.forbidden [(1,136),(2,19),(3,576)]),.base (.forbidden [(0,160),(2,19),(3,576)]),.base (.forbidden [(1,192),(2,544),(3,19)]),.base (.forbidden [(0,384),(2,544),(3,19)]),.base (.forbidden [(1,384),(2,544),(3,19)]),.base (.forbidden [(0,384),(2,19),(3,576)]),.base (.forbidden [(1,384),(2,19),(3,576)]),.base (.forbidden [(0,28),(1,129),(2,544)])]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.forbidden [(1,129),(2,544),(3,28)]),.base (.forbidden [(1,129),(2,28),(3,576)]),.base (.forbidden [(0,513),(1,130),(2,28)]),.base (.forbidden [(0,513),(1,130),(3,28)]),.base (.forbidden [(0,28),(1,130),(2,544)]),.base (.forbidden [(0,513),(2,28),(3,258)]),.base (.forbidden [(0,28),(2,544),(3,258)]),.base (.forbidden [(0,28),(2,258),(3,576)])]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.forbidden [(0,513),(1,384),(2,28)]),.base (.forbidden [(0,513),(1,384),(3,28)]),.base (.forbidden [(0,28),(1,384),(2,544)]),.base (.forbidden [(0,384),(2,544),(3,28)]),.base (.forbidden [(0,384),(2,28),(3,576)]),.base (.forbidden [(0,384),(1,528),(3,37)]),.base (.forbidden [(0,384),(1,37),(3,576)]),.base (.forbidden [(0,42),(1,528),(2,129)])]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.forbidden [(1,528),(2,129),(3,42)]),.base (.forbidden [(0,42),(1,129),(3,576)]),.base (.forbidden [(0,513),(1,42),(2,132)]),.base (.forbidden [(0,513),(1,42),(3,132)]),.base (.forbidden [(0,513),(1,132),(3,42)]),.base (.forbidden [(0,42),(1,528),(2,132)]),.base (.forbidden [(0,42),(1,132),(3,576)]),.base (.forbidden [(0,132),(1,42),(3,576)])]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.forbidden [(0,513),(1,192),(3,42)]),.base (.forbidden [(0,513),(1,42),(2,260)]),.base (.forbidden [(0,513),(1,42),(3,260)]),.base (.forbidden [(0,260),(1,42),(3,576)]),.base (.forbidden [(0,513),(1,42),(3,384)]),.base (.forbidden [(0,513),(1,384),(3,42)]),.base (.forbidden [(0,42),(1,528),(3,384)]),.base (.forbidden [(0,384),(1,528),(3,42)])]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.forbidden [(0,42),(1,384),(3,576)]),.base (.forbidden [(0,384),(1,42),(3,576)]),.base (.forbidden [(0,48),(1,130),(2,260)]),.base (.forbidden [(0,48),(1,260),(2,130)]),.base (.forbidden [(1,130),(2,260),(3,48)]),.base (.forbidden [(1,260),(2,130),(3,48)]),.base (.forbidden [(0,48),(1,132),(2,258)]),.base (.forbidden [(0,48),(1,258),(2,132)])]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FQSixPin8
