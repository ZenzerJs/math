import FiveSortedSrc11

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t768 : Array Src := #[.base (.sameRow 3 36 544),.base (.sameRow 3 42 49),.base (.sameRow 3 42 67),.base (.sameRow 3 42 72),.base (.sameRow 3 42 96),.base (.sameRow 3 42 160),.base (.sameRow 3 42 258),.base (.sameRow 3 42 264)]
private theorem ok768 : sourceBatch canon pool i pins db 768 t768=true := by decide +kernel
theorem src776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 776 := sourceExtend h (src768 h) ok768
private def t776 : Array Src := #[.base (.sameRow 3 42 288),.base (.sameRow 3 42 514),.base (.sameRow 3 42 520),.base (.sameRow 3 42 544),.base (.sameRow 3 49 67),.base (.sameRow 3 49 80),.base (.sameRow 3 49 96),.base (.sameRow 3 49 129)]
private theorem ok776 : sourceBatch canon pool i pins db 776 t776=true := by decide +kernel
theorem src784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 784 := sourceExtend h (src776 h) ok776
private def t784 : Array Src := #[.base (.sameRow 3 49 144),.base (.sameRow 3 49 160),.base (.sameRow 3 49 257),.base (.sameRow 3 49 272),.base (.sameRow 3 49 288),.base (.sameRow 3 49 513),.base (.sameRow 3 49 528),.base (.sameRow 3 49 544)]
private theorem ok784 : sourceBatch canon pool i pins db 784 t784=true := by decide +kernel
theorem src792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 792 := sourceExtend h (src784 h) ok784
private def t792 : Array Src := #[.base (.sameRow 3 67 68),.base (.sameRow 3 67 72),.base (.sameRow 3 67 80),.base (.sameRow 3 67 96),.base (.sameRow 3 67 129),.base (.sameRow 3 67 130),.base (.sameRow 3 67 192),.base (.sameRow 3 67 257)]
private theorem ok792 : sourceBatch canon pool i pins db 792 t792=true := by decide +kernel
theorem src800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 800 := sourceExtend h (src792 h) ok792
private def t800 : Array Src := #[.base (.sameRow 3 67 258),.base (.sameRow 3 67 320),.base (.sameRow 3 67 513),.base (.sameRow 3 67 514),.base (.sameRow 3 67 576),.base (.sameRow 3 68 72),.base (.sameRow 3 68 80),.base (.sameRow 3 68 96)]
private theorem ok800 : sourceBatch canon pool i pins db 800 t800=true := by decide +kernel
theorem src808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 808 := sourceExtend h (src800 h) ok800
private def t808 : Array Src := #[.base (.sameRow 3 68 132),.base (.sameRow 3 68 192),.base (.sameRow 3 68 260),.base (.sameRow 3 68 320),.base (.sameRow 3 68 516),.base (.sameRow 3 68 576),.base (.sameRow 3 72 80),.base (.sameRow 3 72 96)]
private theorem ok808 : sourceBatch canon pool i pins db 808 t808=true := by decide +kernel
theorem src816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 816 := sourceExtend h (src808 h) ok808
private def t816 : Array Src := #[.base (.sameRow 3 72 136),.base (.sameRow 3 72 192),.base (.sameRow 3 72 264),.base (.sameRow 3 72 320),.base (.sameRow 3 72 520),.base (.sameRow 3 72 576),.base (.sameRow 3 80 96),.base (.sameRow 3 80 144)]
private theorem ok816 : sourceBatch canon pool i pins db 816 t816=true := by decide +kernel
theorem src824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 824 := sourceExtend h (src816 h) ok816
private def t824 : Array Src := #[.base (.sameRow 3 80 192),.base (.sameRow 3 80 272),.base (.sameRow 3 80 320),.base (.sameRow 3 80 528),.base (.sameRow 3 80 576),.base (.sameRow 3 96 160),.base (.sameRow 3 96 192),.base (.sameRow 3 96 288)]
private theorem ok824 : sourceBatch canon pool i pins db 824 t824=true := by decide +kernel
theorem src832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 832 := sourceExtend h (src824 h) ok824
end FiveSorted
