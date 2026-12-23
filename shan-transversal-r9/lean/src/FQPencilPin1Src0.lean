import FQPencilPin1SrcInfo

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t0 : Array Src := #[.base (.covering 1 [1,2]),.base (.covering 1 [1,3]),.base (.covering 1 [2,3]),.base (.covering 2 [0,2]),.base (.covering 2 [0,3]),.base (.covering 2 [2,3]),.base (.covering 3 [0,1]),.base (.covering 3 [0,3]),.base (.covering 3 [1,3]),.base (.covering 4 [0,1]),.base (.covering 4 [0,2]),.base (.covering 4 [0,3])]
private theorem ok0 : sourceBatch canon pool i pins db 0 t0=true := by decide +kernel
theorem src12 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 12 := sourceExtend h (src0 h) ok0
private def t12 : Array Src := #[.base (.covering 4 [1,2]),.base (.covering 4 [1,3]),.base (.covering 4 [2,3]),.base (.covering 5 [0,1]),.base (.covering 5 [0,2]),.base (.covering 5 [1,2]),.base (.covering 6 [0,1]),.base (.covering 6 [0,2]),.base (.covering 6 [0,3]),.base (.covering 6 [1,2]),.base (.covering 6 [1,3]),.base (.covering 6 [2,3])]
private theorem ok12 : sourceBatch canon pool i pins db 12 t12=true := by decide +kernel
theorem src24 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 24 := sourceExtend h (src12 h) ok12
private def t24 : Array Src := #[.base (.covering 7 [0,1]),.base (.covering 7 [0,2]),.base (.covering 7 [0,3]),.base (.covering 7 [1,2]),.base (.covering 7 [1,3]),.base (.covering 7 [2,3]),.base (.covering 8 [0,1]),.base (.covering 8 [0,2]),.base (.covering 8 [0,3]),.base (.covering 8 [1,2]),.base (.covering 8 [1,3]),.base (.covering 8 [2,3])]
private theorem ok24 : sourceBatch canon pool i pins db 24 t24=true := by decide +kernel
theorem src36 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 36 := sourceExtend h (src24 h) ok24
private def t36 : Array Src := #[.base (.sameRow 0 7 514),.base (.sameRow 0 10 514),.base (.sameRow 0 12 36),.base (.sameRow 0 12 132),.base (.sameRow 0 18 514),.base (.sameRow 0 20 36),.base (.sameRow 0 20 48),.base (.sameRow 0 20 68),.base (.sameRow 0 20 80),.base (.sameRow 0 20 132),.base (.sameRow 0 20 144),.base (.sameRow 0 20 260)]
private theorem ok36 : sourceBatch canon pool i pins db 36 t36=true := by decide +kernel
theorem src48 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 48 := sourceExtend h (src36 h) ok36
private def t48 : Array Src := #[.base (.sameRow 0 20 272),.base (.sameRow 0 25 48),.base (.sameRow 0 25 72),.base (.sameRow 0 25 80),.base (.sameRow 0 25 97),.base (.sameRow 0 25 136),.base (.sameRow 0 25 144),.base (.sameRow 0 25 264),.base (.sameRow 0 25 272),.base (.sameRow 0 25 385),.base (.sameRow 0 34 514),.base (.sameRow 0 36 40)]
private theorem ok48 : sourceBatch canon pool i pins db 48 t48=true := by decide +kernel
theorem src60 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 60 := sourceExtend h (src48 h) ok48
private def t60 : Array Src := #[.base (.sameRow 0 40 48),.base (.sameRow 0 40 72),.base (.sameRow 0 40 136),.base (.sameRow 0 40 160),.base (.sameRow 0 40 264),.base (.sameRow 0 48 80),.base (.sameRow 0 48 97),.base (.sameRow 0 48 144),.base (.sameRow 0 48 160),.base (.sameRow 0 48 272),.base (.sameRow 0 48 288),.base (.sameRow 0 66 514)]
private theorem ok60 : sourceBatch canon pool i pins db 60 t60=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src60 h) ok60
private def t72 : Array Src := #[.base (.sameRow 0 68 80),.base (.sameRow 0 68 132),.base (.sameRow 0 68 192),.base (.sameRow 0 68 260),.base (.sameRow 0 72 80),.base (.sameRow 0 72 136),.base (.sameRow 0 72 192),.base (.sameRow 0 72 264),.base (.sameRow 0 80 97),.base (.sameRow 0 80 144),.base (.sameRow 0 80 192),.base (.sameRow 0 80 272)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src84 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 84 := sourceExtend h (src72 h) ok72
private def t84 : Array Src := #[.base (.sameRow 0 80 320),.base (.sameRow 0 97 160),.base (.sameRow 0 97 192),.base (.sameRow 0 97 320),.base (.sameRow 0 97 385),.base (.sameRow 0 130 514),.base (.sameRow 0 132 144),.base (.sameRow 0 132 192),.base (.sameRow 0 132 260),.base (.sameRow 0 136 144),.base (.sameRow 0 136 160),.base (.sameRow 0 136 192)]
private theorem ok84 : sourceBatch canon pool i pins db 84 t84=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src84 h) ok84
private def t96 : Array Src := #[.base (.sameRow 0 136 264),.base (.sameRow 0 136 385),.base (.sameRow 0 144 160),.base (.sameRow 0 144 192),.base (.sameRow 0 144 272),.base (.sameRow 0 144 385),.base (.sameRow 0 160 192),.base (.sameRow 0 160 288),.base (.sameRow 0 160 385),.base (.sameRow 0 192 320),.base (.sameRow 0 192 385),.base (.sameRow 0 258 514)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src108 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 108 := sourceExtend h (src96 h) ok96
end FQPencilPin1
