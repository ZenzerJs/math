import FiveSortedSrc16

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1088 : Array Src := #[.base (.sameBlock 1 3 49),.base (.sameBlock 1 3 67),.base (.sameBlock 1 3 68),.base (.sameBlock 1 3 72),.base (.sameBlock 1 3 80),.base (.sameBlock 1 3 96),.base (.sameBlock 1 3 130),.base (.sameBlock 1 3 132)]
private theorem ok1088 : sourceBatch canon pool i pins db 1088 t1088=true := by decide +kernel
theorem src1096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1096 := sourceExtend h (src1088 h) ok1088
private def t1096 : Array Src := #[.base (.sameBlock 1 3 136),.base (.sameBlock 1 3 144),.base (.sameBlock 1 3 160),.base (.sameBlock 1 3 192),.base (.sameBlock 1 3 257),.base (.sameBlock 1 3 258),.base (.sameBlock 1 3 260),.base (.sameBlock 1 3 264)]
private theorem ok1096 : sourceBatch canon pool i pins db 1096 t1096=true := by decide +kernel
theorem src1104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1104 := sourceExtend h (src1096 h) ok1096
private def t1104 : Array Src := #[.base (.sameBlock 1 3 272),.base (.sameBlock 1 3 288),.base (.sameBlock 1 3 320),.base (.sameBlock 1 3 384),.base (.sameBlock 1 3 513),.base (.sameBlock 1 3 514),.base (.sameBlock 1 3 516),.base (.sameBlock 1 3 520)]
private theorem ok1104 : sourceBatch canon pool i pins db 1104 t1104=true := by decide +kernel
theorem src1112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1112 := sourceExtend h (src1104 h) ok1104
private def t1112 : Array Src := #[.base (.sameBlock 1 3 528),.base (.sameBlock 1 3 544),.base (.sameBlock 1 3 576),.base (.sameBlock 1 3 640),.base (.sameBlock 1 3 768),.base (.sameBlock 2 3 24),.base (.sameBlock 2 3 36),.base (.sameBlock 2 3 49)]
private theorem ok1112 : sourceBatch canon pool i pins db 1112 t1112=true := by decide +kernel
theorem src1120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1120 := sourceExtend h (src1112 h) ok1112
private def t1120 : Array Src := #[.base (.sameBlock 2 3 67),.base (.sameBlock 2 3 68),.base (.sameBlock 2 3 72),.base (.sameBlock 2 3 80),.base (.sameBlock 2 3 96),.base (.sameBlock 2 3 130),.base (.sameBlock 2 3 132),.base (.sameBlock 2 3 136)]
private theorem ok1120 : sourceBatch canon pool i pins db 1120 t1120=true := by decide +kernel
theorem src1128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1128 := sourceExtend h (src1120 h) ok1120
private def t1128 : Array Src := #[.base (.sameBlock 2 3 144),.base (.sameBlock 2 3 160),.base (.sameBlock 2 3 192),.base (.sameBlock 2 3 257),.base (.sameBlock 2 3 258),.base (.sameBlock 2 3 260),.base (.sameBlock 2 3 264),.base (.sameBlock 2 3 272)]
private theorem ok1128 : sourceBatch canon pool i pins db 1128 t1128=true := by decide +kernel
theorem src1136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1136 := sourceExtend h (src1128 h) ok1128
private def t1136 : Array Src := #[.base (.sameBlock 2 3 288),.base (.sameBlock 2 3 320),.base (.sameBlock 2 3 384),.base (.sameBlock 2 3 513),.base (.sameBlock 2 3 514),.base (.sameBlock 2 3 516),.base (.sameBlock 2 3 520),.base (.sameBlock 2 3 528)]
private theorem ok1136 : sourceBatch canon pool i pins db 1136 t1136=true := by decide +kernel
theorem src1144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1144 := sourceExtend h (src1136 h) ok1136
private def t1144 : Array Src := #[.base (.sameBlock 2 3 544),.base (.sameBlock 2 3 576),.base (.sameBlock 2 3 640),.base (.sameBlock 2 3 768),.base (.forbidden [(1,13),(3,80),(0,130)]),.base (.forbidden [(2,13),(0,80),(1,130)]),.base (.forbidden [(2,13),(1,80),(0,130)]),.base (.forbidden [(2,13),(3,80),(0,130)])]
private theorem ok1144 : sourceBatch canon pool i pins db 1144 t1144=true := by decide +kernel
theorem src1152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1152 := sourceExtend h (src1144 h) ok1144
end FiveSorted
