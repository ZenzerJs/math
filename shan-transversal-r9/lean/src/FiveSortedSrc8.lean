import FiveSortedSrc7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t512 : Array Src := #[.base (.sameRow 2 22 80),.base (.sameRow 2 22 132),.base (.sameRow 2 22 144),.base (.sameRow 2 22 258),.base (.sameRow 2 22 260),.base (.sameRow 2 22 272),.base (.sameRow 2 22 514),.base (.sameRow 2 22 516)]
private theorem ok512 : sourceBatch canon pool i pins db 512 t512=true := by decide +kernel
theorem src520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 520 := sourceExtend h (src512 h) ok512
private def t520 : Array Src := #[.base (.sameRow 2 22 528),.base (.sameRow 2 24 42),.base (.sameRow 2 24 49),.base (.sameRow 2 24 72),.base (.sameRow 2 24 80),.base (.sameRow 2 24 136),.base (.sameRow 2 24 144),.base (.sameRow 2 24 264)]
private theorem ok520 : sourceBatch canon pool i pins db 520 t520=true := by decide +kernel
theorem src528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 528 := sourceExtend h (src520 h) ok520
private def t528 : Array Src := #[.base (.sameRow 2 24 272),.base (.sameRow 2 24 520),.base (.sameRow 2 24 528),.base (.sameRow 2 36 42),.base (.sameRow 2 36 49),.base (.sameRow 2 36 68),.base (.sameRow 2 36 96),.base (.sameRow 2 36 132)]
private theorem ok528 : sourceBatch canon pool i pins db 528 t528=true := by decide +kernel
theorem src536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 536 := sourceExtend h (src528 h) ok528
private def t536 : Array Src := #[.base (.sameRow 2 36 160),.base (.sameRow 2 36 260),.base (.sameRow 2 36 288),.base (.sameRow 2 36 516),.base (.sameRow 2 36 544),.base (.sameRow 2 42 49),.base (.sameRow 2 42 67),.base (.sameRow 2 42 72)]
private theorem ok536 : sourceBatch canon pool i pins db 536 t536=true := by decide +kernel
theorem src544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 544 := sourceExtend h (src536 h) ok536
private def t544 : Array Src := #[.base (.sameRow 2 42 96),.base (.sameRow 2 42 136),.base (.sameRow 2 42 160),.base (.sameRow 2 42 258),.base (.sameRow 2 42 264),.base (.sameRow 2 42 288),.base (.sameRow 2 42 514),.base (.sameRow 2 42 520)]
private theorem ok544 : sourceBatch canon pool i pins db 544 t544=true := by decide +kernel
theorem src552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 552 := sourceExtend h (src544 h) ok544
private def t552 : Array Src := #[.base (.sameRow 2 42 544),.base (.sameRow 2 49 67),.base (.sameRow 2 49 80),.base (.sameRow 2 49 96),.base (.sameRow 2 49 144),.base (.sameRow 2 49 160),.base (.sameRow 2 49 257),.base (.sameRow 2 49 272)]
private theorem ok552 : sourceBatch canon pool i pins db 552 t552=true := by decide +kernel
theorem src560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 560 := sourceExtend h (src552 h) ok552
private def t560 : Array Src := #[.base (.sameRow 2 49 288),.base (.sameRow 2 49 513),.base (.sameRow 2 49 528),.base (.sameRow 2 49 544),.base (.sameRow 2 67 68),.base (.sameRow 2 67 72),.base (.sameRow 2 67 80),.base (.sameRow 2 67 96)]
private theorem ok560 : sourceBatch canon pool i pins db 560 t560=true := by decide +kernel
theorem src568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 568 := sourceExtend h (src560 h) ok560
private def t568 : Array Src := #[.base (.sameRow 2 67 129),.base (.sameRow 2 67 130),.base (.sameRow 2 67 192),.base (.sameRow 2 67 257),.base (.sameRow 2 67 258),.base (.sameRow 2 67 320),.base (.sameRow 2 67 513),.base (.sameRow 2 67 514)]
private theorem ok568 : sourceBatch canon pool i pins db 568 t568=true := by decide +kernel
theorem src576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 576 := sourceExtend h (src568 h) ok568
end FiveSorted
