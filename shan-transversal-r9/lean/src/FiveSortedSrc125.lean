import FiveSortedSrc124

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8000 : Array Src := #[.base (.forbidden [(3,144),(2,288),(1,520)]),.base (.forbidden [(0,144),(1,288),(2,576)]),.base (.forbidden [(0,144),(2,288),(1,576)]),.base (.forbidden [(0,144),(2,288),(3,576)]),.base (.forbidden [(0,144),(3,288),(1,576)]),.base (.forbidden [(0,144),(3,288),(2,576)]),.base (.forbidden [(1,144),(0,288),(2,576)]),.base (.forbidden [(1,144),(0,288),(3,576)])]
private theorem ok8000 : sourceBatch canon pool i pins db 8000 t8000=true := by decide +kernel
theorem src8008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8008 := sourceExtend h (src8000 h) ok8000
private def t8008 : Array Src := #[.base (.forbidden [(1,144),(2,288),(0,576)]),.base (.forbidden [(1,144),(2,288),(3,576)]),.base (.forbidden [(1,144),(3,288),(0,576)]),.base (.forbidden [(1,144),(3,288),(2,576)]),.base (.forbidden [(2,144),(0,288),(1,576)]),.base (.forbidden [(2,144),(0,288),(3,576)]),.base (.forbidden [(2,144),(1,288),(0,576)]),.base (.forbidden [(2,144),(1,288),(3,576)])]
private theorem ok8008 : sourceBatch canon pool i pins db 8008 t8008=true := by decide +kernel
theorem src8016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8016 := sourceExtend h (src8008 h) ok8008
private def t8016 : Array Src := #[.base (.forbidden [(2,144),(3,288),(0,576)]),.base (.forbidden [(2,144),(3,288),(1,576)]),.base (.forbidden [(3,144),(0,288),(1,576)]),.base (.forbidden [(3,144),(0,288),(2,576)]),.base (.forbidden [(3,144),(1,288),(0,576)]),.base (.forbidden [(3,144),(1,288),(2,576)]),.base (.forbidden [(3,144),(2,288),(0,576)]),.base (.forbidden [(0,144),(1,320),(2,513)])]
private theorem ok8016 : sourceBatch canon pool i pins db 8016 t8016=true := by decide +kernel
theorem src8024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8024 := sourceExtend h (src8016 h) ok8016
private def t8024 : Array Src := #[.base (.forbidden [(0,144),(1,320),(3,513)]),.base (.forbidden [(0,144),(3,320),(1,513)]),.base (.forbidden [(0,144),(3,320),(2,513)]),.base (.forbidden [(1,144),(0,320),(2,513)]),.base (.forbidden [(1,144),(0,320),(3,513)]),.base (.forbidden [(1,144),(2,320),(0,513)]),.base (.forbidden [(1,144),(2,320),(3,513)]),.base (.forbidden [(1,144),(3,320),(0,513)])]
private theorem ok8024 : sourceBatch canon pool i pins db 8024 t8024=true := by decide +kernel
theorem src8032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8032 := sourceExtend h (src8024 h) ok8024
private def t8032 : Array Src := #[.base (.forbidden [(1,144),(3,320),(2,513)]),.base (.forbidden [(2,144),(0,320),(1,513)]),.base (.forbidden [(2,144),(0,320),(3,513)]),.base (.forbidden [(2,144),(1,320),(0,513)]),.base (.forbidden [(2,144),(1,320),(3,513)]),.base (.forbidden [(2,144),(3,320),(0,513)]),.base (.forbidden [(2,144),(3,320),(1,513)]),.base (.forbidden [(3,144),(0,320),(2,513)])]
private theorem ok8032 : sourceBatch canon pool i pins db 8032 t8032=true := by decide +kernel
theorem src8040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8040 := sourceExtend h (src8032 h) ok8032
private def t8040 : Array Src := #[.base (.forbidden [(3,144),(1,320),(2,513)]),.base (.forbidden [(3,144),(2,320),(0,513)]),.base (.forbidden [(3,144),(2,320),(1,513)]),.base (.forbidden [(0,144),(1,320),(2,514)]),.base (.forbidden [(0,144),(1,320),(3,514)]),.base (.forbidden [(0,144),(3,320),(1,514)]),.base (.forbidden [(0,144),(3,320),(2,514)]),.base (.forbidden [(1,144),(0,320),(2,514)])]
private theorem ok8040 : sourceBatch canon pool i pins db 8040 t8040=true := by decide +kernel
theorem src8048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8048 := sourceExtend h (src8040 h) ok8040
private def t8048 : Array Src := #[.base (.forbidden [(1,144),(0,320),(3,514)]),.base (.forbidden [(1,144),(2,320),(0,514)]),.base (.forbidden [(1,144),(2,320),(3,514)]),.base (.forbidden [(1,144),(3,320),(0,514)]),.base (.forbidden [(1,144),(3,320),(2,514)]),.base (.forbidden [(2,144),(0,320),(1,514)]),.base (.forbidden [(2,144),(0,320),(3,514)]),.base (.forbidden [(2,144),(1,320),(0,514)])]
private theorem ok8048 : sourceBatch canon pool i pins db 8048 t8048=true := by decide +kernel
theorem src8056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8056 := sourceExtend h (src8048 h) ok8048
private def t8056 : Array Src := #[.base (.forbidden [(2,144),(1,320),(3,514)]),.base (.forbidden [(2,144),(3,320),(0,514)]),.base (.forbidden [(2,144),(3,320),(1,514)]),.base (.forbidden [(3,144),(0,320),(2,514)]),.base (.forbidden [(3,144),(1,320),(2,514)]),.base (.forbidden [(3,144),(2,320),(0,514)]),.base (.forbidden [(3,144),(2,320),(1,514)]),.base (.forbidden [(0,144),(1,320),(2,516)])]
private theorem ok8056 : sourceBatch canon pool i pins db 8056 t8056=true := by decide +kernel
theorem src8064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8064 := sourceExtend h (src8056 h) ok8056
end FiveSorted
