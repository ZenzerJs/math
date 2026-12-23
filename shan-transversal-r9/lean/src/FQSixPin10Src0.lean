import FQSixPin10SrcInfo

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t0 : Array Src := #[.base (.covering 1 [0,1,2,3]),.base (.covering 2 [0,1,2,3]),.base (.covering 3 [0,1,2,3]),.base (.covering 4 [0,2,3]),.base (.covering 5 [0,1,2]),.base (.covering 5 [0,1,3]),.base (.covering 5 [0,2,3]),.base (.covering 5 [1,2,3])]
private theorem ok0 : sourceBatch canon pool i pins db 0 t0=true := by decide +kernel
theorem src8 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8 := sourceExtend h (src0 h) ok0
private def t8 : Array Src := #[.base (.covering 6 [0,1,2]),.base (.covering 6 [0,1,3]),.base (.covering 6 [0,2,3]),.base (.covering 6 [1,2,3]),.base (.covering 7 [0]),.base (.covering 7 [1]),.base (.covering 7 [3]),.base (.covering 8 [0])]
private theorem ok8 : sourceBatch canon pool i pins db 8 t8=true := by decide +kernel
theorem src16 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 16 := sourceExtend h (src8 h) ok8
private def t16 : Array Src := #[.base (.covering 8 [1]),.base (.covering 8 [2]),.base (.sameRow 0 19 513),.base (.sameRow 0 37 513),.base (.sameRow 0 42 70),.base (.sameRow 0 42 96),.base (.sameRow 0 42 264),.base (.sameRow 0 48 80)]
private theorem ok16 : sourceBatch canon pool i pins db 16 t16=true := by decide +kernel
theorem src24 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 24 := sourceExtend h (src16 h) ok16
private def t24 : Array Src := #[.base (.sameRow 0 48 96),.base (.sameRow 0 70 132),.base (.sameRow 0 73 513),.base (.sameRow 0 80 96),.base (.sameRow 0 129 513),.base (.sameRow 0 130 132),.base (.sameRow 0 130 136),.base (.sameRow 0 130 144)]
private theorem ok24 : sourceBatch canon pool i pins db 24 t24=true := by decide +kernel
theorem src32 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 32 := sourceExtend h (src24 h) ok24
private def t32 : Array Src := #[.base (.sameRow 0 132 160),.base (.sameRow 0 132 192),.base (.sameRow 0 136 144),.base (.sameRow 0 136 192),.base (.sameRow 0 160 192),.base (.sameRow 0 160 384),.base (.sameRow 0 192 384),.base (.sameRow 0 257 513)]
private theorem ok32 : sourceBatch canon pool i pins db 32 t32=true := by decide +kernel
theorem src40 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 40 := sourceExtend h (src32 h) ok32
private def t40 : Array Src := #[.base (.sameRow 0 258 260),.base (.sameRow 0 258 264),.base (.sameRow 0 258 272),.base (.sameRow 0 258 320),.base (.sameRow 0 260 264),.base (.sameRow 0 260 272),.base (.sameRow 0 260 320),.base (.sameRow 0 260 384)]
private theorem ok40 : sourceBatch canon pool i pins db 40 t40=true := by decide +kernel
theorem src48 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 48 := sourceExtend h (src40 h) ok40
private def t48 : Array Src := #[.base (.sameRow 0 264 272),.base (.sameRow 0 264 288),.base (.sameRow 0 288 320),.base (.sameRow 0 288 384),.base (.sameRow 0 320 384),.base (.sameRow 0 513 514),.base (.sameRow 0 513 516),.base (.sameRow 0 513 520)]
private theorem ok48 : sourceBatch canon pool i pins db 48 t48=true := by decide +kernel
theorem src56 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 56 := sourceExtend h (src48 h) ok48
private def t56 : Array Src := #[.base (.sameRow 0 513 528),.base (.sameRow 0 513 544),.base (.sameRow 0 513 576),.base (.sameRow 0 513 640),.base (.sameRow 0 513 768),.base (.sameRow 1 19 528),.base (.sameRow 1 28 528),.base (.sameRow 1 37 42)]
private theorem ok56 : sourceBatch canon pool i pins db 56 t56=true := by decide +kernel
theorem src64 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 64 := sourceExtend h (src56 h) ok56
end FQSixPin10
