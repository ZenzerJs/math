import FiveSortedSrc130

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8384 : Array Src := #[.base (.forbidden [(1,160),(3,320),(0,513)]),.base (.forbidden [(1,160),(3,320),(2,513)]),.base (.forbidden [(2,160),(0,320),(1,513)]),.base (.forbidden [(2,160),(0,320),(3,513)]),.base (.forbidden [(2,160),(1,320),(0,513)]),.base (.forbidden [(2,160),(1,320),(3,513)]),.base (.forbidden [(2,160),(3,320),(0,513)]),.base (.forbidden [(2,160),(3,320),(1,513)])]
private theorem ok8384 : sourceBatch canon pool i pins db 8384 t8384=true := by decide +kernel
theorem src8392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8392 := sourceExtend h (src8384 h) ok8384
private def t8392 : Array Src := #[.base (.forbidden [(3,160),(0,320),(1,513)]),.base (.forbidden [(3,160),(0,320),(2,513)]),.base (.forbidden [(3,160),(1,320),(2,513)]),.base (.forbidden [(3,160),(2,320),(0,513)]),.base (.forbidden [(3,160),(2,320),(1,513)]),.base (.forbidden [(0,160),(1,320),(3,514)]),.base (.forbidden [(0,160),(3,320),(1,514)]),.base (.forbidden [(0,160),(3,320),(2,514)])]
private theorem ok8392 : sourceBatch canon pool i pins db 8392 t8392=true := by decide +kernel
theorem src8400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8400 := sourceExtend h (src8392 h) ok8392
private def t8400 : Array Src := #[.base (.forbidden [(1,160),(0,320),(2,514)]),.base (.forbidden [(1,160),(0,320),(3,514)]),.base (.forbidden [(1,160),(3,320),(0,514)]),.base (.forbidden [(1,160),(3,320),(2,514)]),.base (.forbidden [(2,160),(0,320),(1,514)]),.base (.forbidden [(2,160),(0,320),(3,514)]),.base (.forbidden [(2,160),(1,320),(0,514)]),.base (.forbidden [(2,160),(1,320),(3,514)])]
private theorem ok8400 : sourceBatch canon pool i pins db 8400 t8400=true := by decide +kernel
theorem src8408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8408 := sourceExtend h (src8400 h) ok8400
private def t8408 : Array Src := #[.base (.forbidden [(2,160),(3,320),(0,514)]),.base (.forbidden [(2,160),(3,320),(1,514)]),.base (.forbidden [(3,160),(0,320),(1,514)]),.base (.forbidden [(3,160),(0,320),(2,514)]),.base (.forbidden [(3,160),(1,320),(2,514)]),.base (.forbidden [(3,160),(2,320),(0,514)]),.base (.forbidden [(3,160),(2,320),(1,514)]),.base (.forbidden [(0,160),(1,320),(3,520)])]
private theorem ok8408 : sourceBatch canon pool i pins db 8408 t8408=true := by decide +kernel
theorem src8416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8416 := sourceExtend h (src8408 h) ok8408
private def t8416 : Array Src := #[.base (.forbidden [(0,160),(3,320),(1,520)]),.base (.forbidden [(0,160),(3,320),(2,520)]),.base (.forbidden [(1,160),(0,320),(2,520)]),.base (.forbidden [(1,160),(0,320),(3,520)]),.base (.forbidden [(1,160),(2,320),(0,520)]),.base (.forbidden [(1,160),(3,320),(0,520)]),.base (.forbidden [(1,160),(3,320),(2,520)]),.base (.forbidden [(2,160),(0,320),(1,520)])]
private theorem ok8416 : sourceBatch canon pool i pins db 8416 t8416=true := by decide +kernel
theorem src8424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8424 := sourceExtend h (src8416 h) ok8416
private def t8424 : Array Src := #[.base (.forbidden [(2,160),(0,320),(3,520)]),.base (.forbidden [(2,160),(1,320),(0,520)]),.base (.forbidden [(2,160),(1,320),(3,520)]),.base (.forbidden [(2,160),(3,320),(0,520)]),.base (.forbidden [(2,160),(3,320),(1,520)]),.base (.forbidden [(3,160),(0,320),(1,520)]),.base (.forbidden [(3,160),(0,320),(2,520)]),.base (.forbidden [(3,160),(1,320),(0,520)])]
private theorem ok8424 : sourceBatch canon pool i pins db 8424 t8424=true := by decide +kernel
theorem src8432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8432 := sourceExtend h (src8424 h) ok8424
private def t8432 : Array Src := #[.base (.forbidden [(3,160),(1,320),(2,520)]),.base (.forbidden [(3,160),(2,320),(0,520)]),.base (.forbidden [(3,160),(2,320),(1,520)]),.base (.forbidden [(0,160),(1,320),(2,528)]),.base (.forbidden [(0,160),(1,320),(3,528)]),.base (.forbidden [(0,160),(3,320),(1,528)]),.base (.forbidden [(0,160),(3,320),(2,528)]),.base (.forbidden [(1,160),(0,320),(2,528)])]
private theorem ok8432 : sourceBatch canon pool i pins db 8432 t8432=true := by decide +kernel
theorem src8440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8440 := sourceExtend h (src8432 h) ok8432
private def t8440 : Array Src := #[.base (.forbidden [(1,160),(0,320),(3,528)]),.base (.forbidden [(1,160),(3,320),(0,528)]),.base (.forbidden [(1,160),(3,320),(2,528)]),.base (.forbidden [(2,160),(0,320),(1,528)]),.base (.forbidden [(2,160),(0,320),(3,528)]),.base (.forbidden [(2,160),(1,320),(0,528)]),.base (.forbidden [(2,160),(1,320),(3,528)]),.base (.forbidden [(2,160),(3,320),(0,528)])]
private theorem ok8440 : sourceBatch canon pool i pins db 8440 t8440=true := by decide +kernel
theorem src8448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8448 := sourceExtend h (src8440 h) ok8440
end FiveSorted
