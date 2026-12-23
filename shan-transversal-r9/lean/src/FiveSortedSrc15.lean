import FiveSortedSrc14

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t960 : Array Src := #[.base (.sameBlock 0 1 80),.base (.sameBlock 0 1 96),.base (.sameBlock 0 1 129),.base (.sameBlock 0 1 130),.base (.sameBlock 0 1 132),.base (.sameBlock 0 1 136),.base (.sameBlock 0 1 144),.base (.sameBlock 0 1 160)]
private theorem ok960 : sourceBatch canon pool i pins db 960 t960=true := by decide +kernel
theorem src968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 968 := sourceExtend h (src960 h) ok960
private def t968 : Array Src := #[.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 257),.base (.sameBlock 0 1 258),.base (.sameBlock 0 1 260),.base (.sameBlock 0 1 264),.base (.sameBlock 0 1 272),.base (.sameBlock 0 1 288),.base (.sameBlock 0 1 320)]
private theorem ok968 : sourceBatch canon pool i pins db 968 t968=true := by decide +kernel
theorem src976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 976 := sourceExtend h (src968 h) ok968
private def t976 : Array Src := #[.base (.sameBlock 0 1 384),.base (.sameBlock 0 1 513),.base (.sameBlock 0 1 514),.base (.sameBlock 0 1 516),.base (.sameBlock 0 1 520),.base (.sameBlock 0 1 528),.base (.sameBlock 0 1 544),.base (.sameBlock 0 1 576)]
private theorem ok976 : sourceBatch canon pool i pins db 976 t976=true := by decide +kernel
theorem src984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 984 := sourceExtend h (src976 h) ok976
private def t984 : Array Src := #[.base (.sameBlock 0 1 640),.base (.sameBlock 0 1 768),.base (.sameBlock 0 2 13),.base (.sameBlock 0 2 22),.base (.sameBlock 0 2 24),.base (.sameBlock 0 2 36),.base (.sameBlock 0 2 67),.base (.sameBlock 0 2 68)]
private theorem ok984 : sourceBatch canon pool i pins db 984 t984=true := by decide +kernel
theorem src992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 992 := sourceExtend h (src984 h) ok984
private def t992 : Array Src := #[.base (.sameBlock 0 2 72),.base (.sameBlock 0 2 80),.base (.sameBlock 0 2 96),.base (.sameBlock 0 2 129),.base (.sameBlock 0 2 130),.base (.sameBlock 0 2 132),.base (.sameBlock 0 2 136),.base (.sameBlock 0 2 144)]
private theorem ok992 : sourceBatch canon pool i pins db 992 t992=true := by decide +kernel
theorem src1000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1000 := sourceExtend h (src992 h) ok992
private def t1000 : Array Src := #[.base (.sameBlock 0 2 160),.base (.sameBlock 0 2 192),.base (.sameBlock 0 2 257),.base (.sameBlock 0 2 258),.base (.sameBlock 0 2 260),.base (.sameBlock 0 2 264),.base (.sameBlock 0 2 272),.base (.sameBlock 0 2 288)]
private theorem ok1000 : sourceBatch canon pool i pins db 1000 t1000=true := by decide +kernel
theorem src1008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1008 := sourceExtend h (src1000 h) ok1000
private def t1008 : Array Src := #[.base (.sameBlock 0 2 320),.base (.sameBlock 0 2 384),.base (.sameBlock 0 2 513),.base (.sameBlock 0 2 514),.base (.sameBlock 0 2 516),.base (.sameBlock 0 2 520),.base (.sameBlock 0 2 528),.base (.sameBlock 0 2 544)]
private theorem ok1008 : sourceBatch canon pool i pins db 1008 t1008=true := by decide +kernel
theorem src1016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1016 := sourceExtend h (src1008 h) ok1008
private def t1016 : Array Src := #[.base (.sameBlock 0 2 576),.base (.sameBlock 0 2 768),.base (.sameBlock 0 3 13),.base (.sameBlock 0 3 22),.base (.sameBlock 0 3 24),.base (.sameBlock 0 3 36),.base (.sameBlock 0 3 67),.base (.sameBlock 0 3 68)]
private theorem ok1016 : sourceBatch canon pool i pins db 1016 t1016=true := by decide +kernel
theorem src1024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1024 := sourceExtend h (src1016 h) ok1016
end FiveSorted
