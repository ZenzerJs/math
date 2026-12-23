import FiveSortedSrc21

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1408 : Array Src := #[.base (.forbidden [(1,13),(0,144),(3,288)]),.base (.forbidden [(1,13),(2,144),(0,288)]),.base (.forbidden [(2,13),(1,144),(0,288)]),.base (.forbidden [(2,13),(1,144),(3,288)]),.base (.forbidden [(3,13),(1,144),(0,288)]),.base (.forbidden [(3,13),(1,144),(2,288)]),.base (.forbidden [(3,13),(2,144),(0,288)]),.base (.forbidden [(3,13),(2,144),(1,288)])]
private theorem ok1408 : sourceBatch canon pool i pins db 1408 t1408=true := by decide +kernel
theorem src1416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1416 := sourceExtend h (src1408 h) ok1408
private def t1416 : Array Src := #[.base (.forbidden [(0,13),(1,144),(2,320)]),.base (.forbidden [(0,13),(1,144),(3,320)]),.base (.forbidden [(0,13),(2,144),(1,320)]),.base (.forbidden [(0,13),(2,144),(3,320)]),.base (.forbidden [(0,13),(3,144),(2,320)]),.base (.forbidden [(1,13),(0,144),(3,320)]),.base (.forbidden [(1,13),(2,144),(3,320)]),.base (.forbidden [(1,13),(3,144),(0,320)])]
private theorem ok1416 : sourceBatch canon pool i pins db 1416 t1416=true := by decide +kernel
theorem src1424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1424 := sourceExtend h (src1416 h) ok1416
private def t1424 : Array Src := #[.base (.forbidden [(1,13),(3,144),(2,320)]),.base (.forbidden [(2,13),(0,144),(3,320)]),.base (.forbidden [(2,13),(1,144),(0,320)]),.base (.forbidden [(2,13),(1,144),(3,320)]),.base (.forbidden [(3,13),(0,144),(1,320)]),.base (.forbidden [(3,13),(1,144),(0,320)]),.base (.forbidden [(3,13),(1,144),(2,320)]),.base (.forbidden [(3,13),(2,144),(0,320)])]
private theorem ok1424 : sourceBatch canon pool i pins db 1424 t1424=true := by decide +kernel
theorem src1432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1432 := sourceExtend h (src1424 h) ok1424
private def t1432 : Array Src := #[.base (.forbidden [(3,13),(2,144),(1,320)]),.base (.forbidden [(0,13),(1,144),(2,514)]),.base (.forbidden [(0,13),(2,144),(1,514)]),.base (.forbidden [(0,13),(2,144),(3,514)]),.base (.forbidden [(1,13),(0,144),(2,514)]),.base (.forbidden [(1,13),(2,144),(0,514)]),.base (.forbidden [(1,13),(2,144),(3,514)]),.base (.forbidden [(2,13),(1,144),(0,514)])]
private theorem ok1432 : sourceBatch canon pool i pins db 1432 t1432=true := by decide +kernel
theorem src1440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1440 := sourceExtend h (src1432 h) ok1432
private def t1440 : Array Src := #[.base (.forbidden [(2,13),(1,144),(3,514)]),.base (.forbidden [(3,13),(1,144),(0,514)]),.base (.forbidden [(3,13),(1,144),(2,514)]),.base (.forbidden [(3,13),(2,144),(0,514)]),.base (.forbidden [(3,13),(2,144),(1,514)]),.base (.forbidden [(0,13),(1,144),(2,544)]),.base (.forbidden [(0,13),(1,144),(3,544)]),.base (.forbidden [(0,13),(2,144),(1,544)])]
private theorem ok1440 : sourceBatch canon pool i pins db 1440 t1440=true := by decide +kernel
theorem src1448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1448 := sourceExtend h (src1440 h) ok1440
private def t1448 : Array Src := #[.base (.forbidden [(0,13),(2,144),(3,544)]),.base (.forbidden [(0,13),(3,144),(1,544)]),.base (.forbidden [(0,13),(3,144),(2,544)]),.base (.forbidden [(1,13),(0,144),(2,544)]),.base (.forbidden [(1,13),(2,144),(0,544)]),.base (.forbidden [(1,13),(2,144),(3,544)]),.base (.forbidden [(2,13),(1,144),(0,544)]),.base (.forbidden [(2,13),(1,144),(3,544)])]
private theorem ok1448 : sourceBatch canon pool i pins db 1448 t1448=true := by decide +kernel
theorem src1456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1456 := sourceExtend h (src1448 h) ok1448
private def t1456 : Array Src := #[.base (.forbidden [(3,13),(1,144),(0,544)]),.base (.forbidden [(3,13),(1,144),(2,544)]),.base (.forbidden [(3,13),(2,144),(0,544)]),.base (.forbidden [(3,13),(2,144),(1,544)]),.base (.forbidden [(0,13),(1,144),(2,576)]),.base (.forbidden [(0,13),(1,144),(3,576)]),.base (.forbidden [(0,13),(2,144),(1,576)]),.base (.forbidden [(0,13),(2,144),(3,576)])]
private theorem ok1456 : sourceBatch canon pool i pins db 1456 t1456=true := by decide +kernel
theorem src1464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1464 := sourceExtend h (src1456 h) ok1456
private def t1464 : Array Src := #[.base (.forbidden [(1,13),(0,144),(2,576)]),.base (.forbidden [(1,13),(0,144),(3,576)]),.base (.forbidden [(1,13),(2,144),(0,576)]),.base (.forbidden [(1,13),(2,144),(3,576)]),.base (.forbidden [(2,13),(0,144),(1,576)]),.base (.forbidden [(2,13),(1,144),(0,576)]),.base (.forbidden [(2,13),(1,144),(3,576)]),.base (.forbidden [(3,13),(0,144),(1,576)])]
private theorem ok1464 : sourceBatch canon pool i pins db 1464 t1464=true := by decide +kernel
theorem src1472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1472 := sourceExtend h (src1464 h) ok1464
end FiveSorted
