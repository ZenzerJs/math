import FiveSortedSrc69

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4480 : Array Src := #[.base (.forbidden [(2,49),(1,192),(0,260)]),.base (.forbidden [(2,49),(1,192),(3,260)]),.base (.forbidden [(3,49),(1,192),(0,260)]),.base (.forbidden [(3,49),(1,192),(2,260)]),.base (.forbidden [(3,49),(2,192),(0,260)]),.base (.forbidden [(3,49),(2,192),(1,260)]),.base (.forbidden [(0,49),(1,192),(3,264)]),.base (.forbidden [(0,49),(2,192),(1,264)])]
private theorem ok4480 : sourceBatch canon pool i pins db 4480 t4480=true := by decide +kernel
theorem src4488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4488 := sourceExtend h (src4480 h) ok4480
private def t4488 : Array Src := #[.base (.forbidden [(0,49),(2,192),(3,264)]),.base (.forbidden [(0,49),(3,192),(1,264)]),.base (.forbidden [(0,49),(3,192),(2,264)]),.base (.forbidden [(1,49),(2,192),(0,264)]),.base (.forbidden [(1,49),(2,192),(3,264)]),.base (.forbidden [(1,49),(3,192),(0,264)]),.base (.forbidden [(1,49),(3,192),(2,264)]),.base (.forbidden [(2,49),(1,192),(3,264)])]
private theorem ok4488 : sourceBatch canon pool i pins db 4488 t4488=true := by decide +kernel
theorem src4496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4496 := sourceExtend h (src4488 h) ok4488
private def t4496 : Array Src := #[.base (.forbidden [(3,49),(1,192),(0,264)]),.base (.forbidden [(3,49),(2,192),(0,264)]),.base (.forbidden [(3,49),(2,192),(1,264)]),.base (.forbidden [(0,49),(1,192),(2,514)]),.base (.forbidden [(0,49),(2,192),(1,514)]),.base (.forbidden [(0,49),(2,192),(3,514)]),.base (.forbidden [(0,49),(3,192),(1,514)]),.base (.forbidden [(0,49),(3,192),(2,514)])]
private theorem ok4496 : sourceBatch canon pool i pins db 4496 t4496=true := by decide +kernel
theorem src4504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4504 := sourceExtend h (src4496 h) ok4496
private def t4504 : Array Src := #[.base (.forbidden [(1,49),(2,192),(0,514)]),.base (.forbidden [(1,49),(2,192),(3,514)]),.base (.forbidden [(1,49),(3,192),(0,514)]),.base (.forbidden [(1,49),(3,192),(2,514)]),.base (.forbidden [(2,49),(1,192),(0,514)]),.base (.forbidden [(2,49),(3,192),(0,514)]),.base (.forbidden [(3,49),(1,192),(0,514)]),.base (.forbidden [(3,49),(1,192),(2,514)])]
private theorem ok4504 : sourceBatch canon pool i pins db 4504 t4504=true := by decide +kernel
theorem src4512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4512 := sourceExtend h (src4504 h) ok4504
private def t4512 : Array Src := #[.base (.forbidden [(3,49),(2,192),(0,514)]),.base (.forbidden [(3,49),(2,192),(1,514)]),.base (.forbidden [(0,49),(1,192),(2,516)]),.base (.forbidden [(0,49),(2,192),(1,516)]),.base (.forbidden [(0,49),(2,192),(3,516)]),.base (.forbidden [(0,49),(3,192),(1,516)]),.base (.forbidden [(0,49),(3,192),(2,516)]),.base (.forbidden [(1,49),(2,192),(0,516)])]
private theorem ok4512 : sourceBatch canon pool i pins db 4512 t4512=true := by decide +kernel
theorem src4520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4520 := sourceExtend h (src4512 h) ok4512
private def t4520 : Array Src := #[.base (.forbidden [(1,49),(2,192),(3,516)]),.base (.forbidden [(1,49),(3,192),(0,516)]),.base (.forbidden [(1,49),(3,192),(2,516)]),.base (.forbidden [(2,49),(1,192),(0,516)]),.base (.forbidden [(3,49),(1,192),(0,516)]),.base (.forbidden [(3,49),(1,192),(2,516)]),.base (.forbidden [(3,49),(2,192),(0,516)]),.base (.forbidden [(3,49),(2,192),(1,516)])]
private theorem ok4520 : sourceBatch canon pool i pins db 4520 t4520=true := by decide +kernel
theorem src4528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4528 := sourceExtend h (src4520 h) ok4520
private def t4528 : Array Src := #[.base (.forbidden [(0,49),(1,192),(2,520)]),.base (.forbidden [(0,49),(2,192),(1,520)]),.base (.forbidden [(0,49),(2,192),(3,520)]),.base (.forbidden [(0,49),(3,192),(1,520)]),.base (.forbidden [(0,49),(3,192),(2,520)]),.base (.forbidden [(1,49),(2,192),(0,520)]),.base (.forbidden [(1,49),(2,192),(3,520)]),.base (.forbidden [(1,49),(3,192),(0,520)])]
private theorem ok4528 : sourceBatch canon pool i pins db 4528 t4528=true := by decide +kernel
theorem src4536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4536 := sourceExtend h (src4528 h) ok4528
private def t4536 : Array Src := #[.base (.forbidden [(1,49),(3,192),(2,520)]),.base (.forbidden [(2,49),(1,192),(0,520)]),.base (.forbidden [(2,49),(3,192),(1,520)]),.base (.forbidden [(3,49),(1,192),(0,520)]),.base (.forbidden [(3,49),(1,192),(2,520)]),.base (.forbidden [(3,49),(2,192),(0,520)]),.base (.forbidden [(3,49),(2,192),(1,520)]),.base (.forbidden [(0,49),(2,192),(1,768)])]
private theorem ok4536 : sourceBatch canon pool i pins db 4536 t4536=true := by decide +kernel
theorem src4544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4544 := sourceExtend h (src4536 h) ok4536
end FiveSorted
