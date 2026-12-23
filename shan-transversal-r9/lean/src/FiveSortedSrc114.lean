import FiveSortedSrc113

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7296 : Array Src := #[.base (.forbidden [(0,132),(2,320),(3,513)]),.base (.forbidden [(0,132),(3,320),(1,513)]),.base (.forbidden [(0,132),(3,320),(2,513)]),.base (.forbidden [(1,132),(0,320),(2,513)]),.base (.forbidden [(1,132),(0,320),(3,513)]),.base (.forbidden [(1,132),(2,320),(0,513)]),.base (.forbidden [(1,132),(2,320),(3,513)]),.base (.forbidden [(1,132),(3,320),(0,513)])]
private theorem ok7296 : sourceBatch canon pool i pins db 7296 t7296=true := by decide +kernel
theorem src7304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7304 := sourceExtend h (src7296 h) ok7296
private def t7304 : Array Src := #[.base (.forbidden [(1,132),(3,320),(2,513)]),.base (.forbidden [(2,132),(0,320),(1,513)]),.base (.forbidden [(2,132),(0,320),(3,513)]),.base (.forbidden [(2,132),(1,320),(3,513)]),.base (.forbidden [(2,132),(3,320),(1,513)]),.base (.forbidden [(3,132),(2,320),(1,513)]),.base (.forbidden [(0,132),(1,320),(2,514)]),.base (.forbidden [(0,132),(1,320),(3,514)])]
private theorem ok7304 : sourceBatch canon pool i pins db 7304 t7304=true := by decide +kernel
theorem src7312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7312 := sourceExtend h (src7304 h) ok7304
private def t7312 : Array Src := #[.base (.forbidden [(0,132),(2,320),(1,514)]),.base (.forbidden [(0,132),(2,320),(3,514)]),.base (.forbidden [(0,132),(3,320),(1,514)]),.base (.forbidden [(0,132),(3,320),(2,514)]),.base (.forbidden [(1,132),(0,320),(2,514)]),.base (.forbidden [(1,132),(0,320),(3,514)]),.base (.forbidden [(1,132),(2,320),(0,514)]),.base (.forbidden [(1,132),(2,320),(3,514)])]
private theorem ok7312 : sourceBatch canon pool i pins db 7312 t7312=true := by decide +kernel
theorem src7320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7320 := sourceExtend h (src7312 h) ok7312
private def t7320 : Array Src := #[.base (.forbidden [(1,132),(3,320),(0,514)]),.base (.forbidden [(1,132),(3,320),(2,514)]),.base (.forbidden [(2,132),(0,320),(1,514)]),.base (.forbidden [(2,132),(0,320),(3,514)]),.base (.forbidden [(2,132),(1,320),(0,514)]),.base (.forbidden [(2,132),(1,320),(3,514)]),.base (.forbidden [(2,132),(3,320),(0,514)]),.base (.forbidden [(2,132),(3,320),(1,514)])]
private theorem ok7320 : sourceBatch canon pool i pins db 7320 t7320=true := by decide +kernel
theorem src7328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7328 := sourceExtend h (src7320 h) ok7320
private def t7328 : Array Src := #[.base (.forbidden [(3,132),(2,320),(1,514)]),.base (.forbidden [(0,132),(1,320),(2,520)]),.base (.forbidden [(0,132),(1,320),(3,520)]),.base (.forbidden [(0,132),(2,320),(1,520)]),.base (.forbidden [(0,132),(2,320),(3,520)]),.base (.forbidden [(0,132),(3,320),(1,520)]),.base (.forbidden [(0,132),(3,320),(2,520)]),.base (.forbidden [(1,132),(0,320),(2,520)])]
private theorem ok7328 : sourceBatch canon pool i pins db 7328 t7328=true := by decide +kernel
theorem src7336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7336 := sourceExtend h (src7328 h) ok7328
private def t7336 : Array Src := #[.base (.forbidden [(1,132),(0,320),(3,520)]),.base (.forbidden [(1,132),(2,320),(0,520)]),.base (.forbidden [(1,132),(3,320),(0,520)]),.base (.forbidden [(1,132),(3,320),(2,520)]),.base (.forbidden [(2,132),(0,320),(1,520)]),.base (.forbidden [(2,132),(0,320),(3,520)]),.base (.forbidden [(2,132),(1,320),(0,520)]),.base (.forbidden [(2,132),(1,320),(3,520)])]
private theorem ok7336 : sourceBatch canon pool i pins db 7336 t7336=true := by decide +kernel
theorem src7344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7344 := sourceExtend h (src7336 h) ok7336
private def t7344 : Array Src := #[.base (.forbidden [(2,132),(3,320),(0,520)]),.base (.forbidden [(3,132),(1,320),(0,520)]),.base (.forbidden [(3,132),(2,320),(0,520)]),.base (.forbidden [(0,132),(1,320),(2,528)]),.base (.forbidden [(0,132),(1,320),(3,528)]),.base (.forbidden [(0,132),(2,320),(1,528)]),.base (.forbidden [(0,132),(2,320),(3,528)]),.base (.forbidden [(0,132),(3,320),(1,528)])]
private theorem ok7344 : sourceBatch canon pool i pins db 7344 t7344=true := by decide +kernel
theorem src7352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7352 := sourceExtend h (src7344 h) ok7344
private def t7352 : Array Src := #[.base (.forbidden [(0,132),(3,320),(2,528)]),.base (.forbidden [(1,132),(0,320),(2,528)]),.base (.forbidden [(1,132),(0,320),(3,528)]),.base (.forbidden [(1,132),(2,320),(0,528)]),.base (.forbidden [(1,132),(2,320),(3,528)]),.base (.forbidden [(1,132),(3,320),(0,528)]),.base (.forbidden [(1,132),(3,320),(2,528)]),.base (.forbidden [(2,132),(0,320),(1,528)])]
private theorem ok7352 : sourceBatch canon pool i pins db 7352 t7352=true := by decide +kernel
theorem src7360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7360 := sourceExtend h (src7352 h) ok7352
end FiveSorted
