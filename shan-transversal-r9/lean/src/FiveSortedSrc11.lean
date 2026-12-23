import FiveSortedSrc10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t704 : Array Src := #[.base (.sameRow 2 516 520),.base (.sameRow 2 516 528),.base (.sameRow 2 516 544),.base (.sameRow 2 516 576),.base (.sameRow 2 516 768),.base (.sameRow 2 520 528),.base (.sameRow 2 520 544),.base (.sameRow 2 520 576)]
private theorem ok704 : sourceBatch canon pool i pins db 704 t704=true := by decide +kernel
theorem src712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 712 := sourceExtend h (src704 h) ok704
private def t712 : Array Src := #[.base (.sameRow 2 520 640),.base (.sameRow 2 520 768),.base (.sameRow 2 528 544),.base (.sameRow 2 528 576),.base (.sameRow 2 528 640),.base (.sameRow 2 528 768),.base (.sameRow 2 544 576),.base (.sameRow 2 544 768)]
private theorem ok712 : sourceBatch canon pool i pins db 712 t712=true := by decide +kernel
theorem src720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 720 := sourceExtend h (src712 h) ok712
private def t720 : Array Src := #[.base (.sameRow 2 576 640),.base (.sameRow 2 576 768),.base (.sameRow 3 13 22),.base (.sameRow 3 13 24),.base (.sameRow 3 13 36),.base (.sameRow 3 13 42),.base (.sameRow 3 13 49),.base (.sameRow 3 13 67)]
private theorem ok720 : sourceBatch canon pool i pins db 720 t720=true := by decide +kernel
theorem src728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 728 := sourceExtend h (src720 h) ok720
private def t728 : Array Src := #[.base (.sameRow 3 13 68),.base (.sameRow 3 13 72),.base (.sameRow 3 13 257),.base (.sameRow 3 13 260),.base (.sameRow 3 13 264),.base (.sameRow 3 13 513),.base (.sameRow 3 13 516),.base (.sameRow 3 13 520)]
private theorem ok728 : sourceBatch canon pool i pins db 728 t728=true := by decide +kernel
theorem src736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 736 := sourceExtend h (src728 h) ok728
private def t736 : Array Src := #[.base (.sameRow 3 22 24),.base (.sameRow 3 22 36),.base (.sameRow 3 22 42),.base (.sameRow 3 22 49),.base (.sameRow 3 22 67),.base (.sameRow 3 22 68),.base (.sameRow 3 22 80),.base (.sameRow 3 22 144)]
private theorem ok736 : sourceBatch canon pool i pins db 736 t736=true := by decide +kernel
theorem src744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 744 := sourceExtend h (src736 h) ok736
private def t744 : Array Src := #[.base (.sameRow 3 22 258),.base (.sameRow 3 22 260),.base (.sameRow 3 22 272),.base (.sameRow 3 22 514),.base (.sameRow 3 22 516),.base (.sameRow 3 22 528),.base (.sameRow 3 24 42),.base (.sameRow 3 24 49)]
private theorem ok744 : sourceBatch canon pool i pins db 744 t744=true := by decide +kernel
theorem src752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 752 := sourceExtend h (src744 h) ok744
private def t752 : Array Src := #[.base (.sameRow 3 24 72),.base (.sameRow 3 24 80),.base (.sameRow 3 24 136),.base (.sameRow 3 24 264),.base (.sameRow 3 24 272),.base (.sameRow 3 24 520),.base (.sameRow 3 24 528),.base (.sameRow 3 36 42)]
private theorem ok752 : sourceBatch canon pool i pins db 752 t752=true := by decide +kernel
theorem src760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 760 := sourceExtend h (src752 h) ok752
private def t760 : Array Src := #[.base (.sameRow 3 36 49),.base (.sameRow 3 36 68),.base (.sameRow 3 36 96),.base (.sameRow 3 36 132),.base (.sameRow 3 36 160),.base (.sameRow 3 36 260),.base (.sameRow 3 36 288),.base (.sameRow 3 36 516)]
private theorem ok760 : sourceBatch canon pool i pins db 760 t760=true := by decide +kernel
theorem src768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 768 := sourceExtend h (src760 h) ok760
end FiveSorted
