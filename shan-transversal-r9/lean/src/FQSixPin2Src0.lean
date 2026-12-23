import FQSixPin2SrcInfo

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t0 : Array Src := #[.base (.covering 3 [0,1,2,3]),.base (.covering 4 [0,1,2]),.base (.covering 4 [0,1,3]),.base (.covering 4 [0,2,3]),.base (.covering 4 [1,2,3]),.base (.covering 5 [0,1,2]),.base (.covering 5 [0,1,3]),.base (.covering 5 [0,2,3])]
private theorem ok0 : sourceBatch canon pool i pins db 0 t0=true := by decide +kernel
theorem src8 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8 := sourceExtend h (src0 h) ok0
private def t8 : Array Src := #[.base (.covering 5 [1,2,3]),.base (.covering 6 [0,1,2]),.base (.covering 6 [0,1,3]),.base (.covering 6 [0,2,3]),.base (.covering 6 [1,2,3]),.base (.covering 7 [0]),.base (.covering 7 [1]),.base (.covering 7 [2])]
private theorem ok8 : sourceBatch canon pool i pins db 8 t8=true := by decide +kernel
theorem src16 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 16 := sourceExtend h (src8 h) ok8
private def t16 : Array Src := #[.base (.covering 8 [0]),.base (.covering 8 [1]),.base (.covering 8 [2]),.base (.covering 8 [3]),.base (.sameRow 0 19 513),.base (.sameRow 0 28 70),.base (.sameRow 0 28 132),.base (.sameRow 0 28 136)]
private theorem ok16 : sourceBatch canon pool i pins db 16 t16=true := by decide +kernel
theorem src24 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 24 := sourceExtend h (src16 h) ok16
private def t24 : Array Src := #[.base (.sameRow 0 28 272),.base (.sameRow 0 37 513),.base (.sameRow 0 42 130),.base (.sameRow 0 42 136),.base (.sameRow 0 42 160),.base (.sameRow 0 48 144),.base (.sameRow 0 48 272),.base (.sameRow 0 48 288)]
private theorem ok24 : sourceBatch canon pool i pins db 24 t24=true := by decide +kernel
theorem src32 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 32 := sourceExtend h (src24 h) ok24
private def t32 : Array Src := #[.base (.sameRow 0 70 130),.base (.sameRow 0 70 132),.base (.sameRow 0 73 513),.base (.sameRow 0 80 192),.base (.sameRow 0 80 272),.base (.sameRow 0 96 192),.base (.sameRow 0 96 288),.base (.sameRow 0 96 320)]
private theorem ok32 : sourceBatch canon pool i pins db 32 t32=true := by decide +kernel
theorem src40 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 40 := sourceExtend h (src32 h) ok32
private def t40 : Array Src := #[.base (.sameRow 0 129 513),.base (.sameRow 0 130 258),.base (.sameRow 0 132 260),.base (.sameRow 0 136 144),.base (.sameRow 0 136 160),.base (.sameRow 0 136 192),.base (.sameRow 0 136 264),.base (.sameRow 0 136 384)]
private theorem ok40 : sourceBatch canon pool i pins db 40 t40=true := by decide +kernel
theorem src48 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 48 := sourceExtend h (src40 h) ok40
private def t48 : Array Src := #[.base (.sameRow 0 144 160),.base (.sameRow 0 144 192),.base (.sameRow 0 144 272),.base (.sameRow 0 144 384),.base (.sameRow 0 192 320),.base (.sameRow 0 257 513),.base (.sameRow 0 264 272),.base (.sameRow 0 264 288)]
private theorem ok48 : sourceBatch canon pool i pins db 48 t48=true := by decide +kernel
theorem src56 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 56 := sourceExtend h (src48 h) ok48
private def t56 : Array Src := #[.base (.sameRow 0 264 384),.base (.sameRow 0 272 288),.base (.sameRow 0 272 384),.base (.sameRow 0 288 384),.base (.sameRow 0 320 384),.base (.sameRow 0 513 520),.base (.sameRow 0 513 528),.base (.sameRow 0 513 544)]
private theorem ok56 : sourceBatch canon pool i pins db 56 t56=true := by decide +kernel
theorem src64 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 64 := sourceExtend h (src56 h) ok56
end FQSixPin2
