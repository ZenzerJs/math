import FiveSortedSrc15

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1024 : Array Src := #[.base (.sameBlock 0 3 72),.base (.sameBlock 0 3 80),.base (.sameBlock 0 3 96),.base (.sameBlock 0 3 129),.base (.sameBlock 0 3 130),.base (.sameBlock 0 3 132),.base (.sameBlock 0 3 136),.base (.sameBlock 0 3 144)]
private theorem ok1024 : sourceBatch canon pool i pins db 1024 t1024=true := by decide +kernel
theorem src1032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1032 := sourceExtend h (src1024 h) ok1024
private def t1032 : Array Src := #[.base (.sameBlock 0 3 160),.base (.sameBlock 0 3 192),.base (.sameBlock 0 3 257),.base (.sameBlock 0 3 258),.base (.sameBlock 0 3 260),.base (.sameBlock 0 3 264),.base (.sameBlock 0 3 272),.base (.sameBlock 0 3 288)]
private theorem ok1032 : sourceBatch canon pool i pins db 1032 t1032=true := by decide +kernel
theorem src1040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1040 := sourceExtend h (src1032 h) ok1032
private def t1040 : Array Src := #[.base (.sameBlock 0 3 320),.base (.sameBlock 0 3 384),.base (.sameBlock 0 3 513),.base (.sameBlock 0 3 514),.base (.sameBlock 0 3 516),.base (.sameBlock 0 3 520),.base (.sameBlock 0 3 528),.base (.sameBlock 0 3 544)]
private theorem ok1040 : sourceBatch canon pool i pins db 1040 t1040=true := by decide +kernel
theorem src1048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1048 := sourceExtend h (src1040 h) ok1040
private def t1048 : Array Src := #[.base (.sameBlock 0 3 576),.base (.sameBlock 0 3 640),.base (.sameBlock 0 3 768),.base (.sameBlock 1 2 13),.base (.sameBlock 1 2 22),.base (.sameBlock 1 2 24),.base (.sameBlock 1 2 36),.base (.sameBlock 1 2 42)]
private theorem ok1048 : sourceBatch canon pool i pins db 1048 t1048=true := by decide +kernel
theorem src1056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1056 := sourceExtend h (src1048 h) ok1048
private def t1056 : Array Src := #[.base (.sameBlock 1 2 67),.base (.sameBlock 1 2 68),.base (.sameBlock 1 2 72),.base (.sameBlock 1 2 80),.base (.sameBlock 1 2 96),.base (.sameBlock 1 2 129),.base (.sameBlock 1 2 130),.base (.sameBlock 1 2 132)]
private theorem ok1056 : sourceBatch canon pool i pins db 1056 t1056=true := by decide +kernel
theorem src1064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1064 := sourceExtend h (src1056 h) ok1056
private def t1064 : Array Src := #[.base (.sameBlock 1 2 136),.base (.sameBlock 1 2 144),.base (.sameBlock 1 2 160),.base (.sameBlock 1 2 192),.base (.sameBlock 1 2 257),.base (.sameBlock 1 2 258),.base (.sameBlock 1 2 260),.base (.sameBlock 1 2 264)]
private theorem ok1064 : sourceBatch canon pool i pins db 1064 t1064=true := by decide +kernel
theorem src1072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1072 := sourceExtend h (src1064 h) ok1064
private def t1072 : Array Src := #[.base (.sameBlock 1 2 272),.base (.sameBlock 1 2 288),.base (.sameBlock 1 2 320),.base (.sameBlock 1 2 384),.base (.sameBlock 1 2 513),.base (.sameBlock 1 2 514),.base (.sameBlock 1 2 516),.base (.sameBlock 1 2 520)]
private theorem ok1072 : sourceBatch canon pool i pins db 1072 t1072=true := by decide +kernel
theorem src1080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1080 := sourceExtend h (src1072 h) ok1072
private def t1080 : Array Src := #[.base (.sameBlock 1 2 528),.base (.sameBlock 1 2 544),.base (.sameBlock 1 2 576),.base (.sameBlock 1 2 640),.base (.sameBlock 1 2 768),.base (.sameBlock 1 3 13),.base (.sameBlock 1 3 24),.base (.sameBlock 1 3 36)]
private theorem ok1080 : sourceBatch canon pool i pins db 1080 t1080=true := by decide +kernel
theorem src1088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1088 := sourceExtend h (src1080 h) ok1080
end FiveSorted
