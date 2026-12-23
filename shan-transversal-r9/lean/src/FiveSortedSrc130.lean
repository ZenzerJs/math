import FiveSortedSrc129

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8320 : Array Src := #[.base (.forbidden [(3,160),(1,272),(0,514)]),.base (.forbidden [(3,160),(1,272),(2,514)]),.base (.forbidden [(0,160),(1,272),(2,516)]),.base (.forbidden [(1,160),(0,272),(2,516)]),.base (.forbidden [(1,160),(0,272),(3,516)]),.base (.forbidden [(1,160),(2,272),(0,516)]),.base (.forbidden [(1,160),(2,272),(3,516)]),.base (.forbidden [(1,160),(3,272),(0,516)])]
private theorem ok8320 : sourceBatch canon pool i pins db 8320 t8320=true := by decide +kernel
theorem src8328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8328 := sourceExtend h (src8320 h) ok8320
private def t8328 : Array Src := #[.base (.forbidden [(1,160),(3,272),(2,516)]),.base (.forbidden [(2,160),(0,272),(1,516)]),.base (.forbidden [(2,160),(0,272),(3,516)]),.base (.forbidden [(2,160),(1,272),(0,516)]),.base (.forbidden [(2,160),(1,272),(3,516)]),.base (.forbidden [(2,160),(3,272),(0,516)]),.base (.forbidden [(2,160),(3,272),(1,516)]),.base (.forbidden [(3,160),(0,272),(1,516)])]
private theorem ok8328 : sourceBatch canon pool i pins db 8328 t8328=true := by decide +kernel
theorem src8336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8336 := sourceExtend h (src8328 h) ok8328
private def t8336 : Array Src := #[.base (.forbidden [(3,160),(0,272),(2,516)]),.base (.forbidden [(3,160),(1,272),(0,516)]),.base (.forbidden [(3,160),(1,272),(2,516)]),.base (.forbidden [(0,160),(1,272),(2,520)]),.base (.forbidden [(0,160),(3,272),(2,520)]),.base (.forbidden [(1,160),(0,272),(2,520)]),.base (.forbidden [(1,160),(0,272),(3,520)]),.base (.forbidden [(1,160),(2,272),(0,520)])]
private theorem ok8336 : sourceBatch canon pool i pins db 8336 t8336=true := by decide +kernel
theorem src8344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8344 := sourceExtend h (src8336 h) ok8336
private def t8344 : Array Src := #[.base (.forbidden [(1,160),(2,272),(3,520)]),.base (.forbidden [(1,160),(3,272),(0,520)]),.base (.forbidden [(1,160),(3,272),(2,520)]),.base (.forbidden [(2,160),(0,272),(1,520)]),.base (.forbidden [(2,160),(0,272),(3,520)]),.base (.forbidden [(2,160),(1,272),(0,520)]),.base (.forbidden [(2,160),(1,272),(3,520)]),.base (.forbidden [(2,160),(3,272),(0,520)])]
private theorem ok8344 : sourceBatch canon pool i pins db 8344 t8344=true := by decide +kernel
theorem src8352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8352 := sourceExtend h (src8344 h) ok8344
private def t8352 : Array Src := #[.base (.forbidden [(2,160),(3,272),(1,520)]),.base (.forbidden [(3,160),(0,272),(1,520)]),.base (.forbidden [(3,160),(0,272),(2,520)]),.base (.forbidden [(3,160),(1,272),(0,520)]),.base (.forbidden [(3,160),(1,272),(2,520)]),.base (.forbidden [(3,160),(2,272),(0,520)]),.base (.forbidden [(3,160),(2,272),(1,520)]),.base (.forbidden [(0,160),(1,272),(2,576)])]
private theorem ok8352 : sourceBatch canon pool i pins db 8352 t8352=true := by decide +kernel
theorem src8360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8360 := sourceExtend h (src8352 h) ok8352
private def t8360 : Array Src := #[.base (.forbidden [(0,160),(2,272),(3,576)]),.base (.forbidden [(0,160),(3,272),(2,576)]),.base (.forbidden [(1,160),(0,272),(2,576)]),.base (.forbidden [(1,160),(0,272),(3,576)]),.base (.forbidden [(1,160),(2,272),(0,576)]),.base (.forbidden [(1,160),(2,272),(3,576)]),.base (.forbidden [(1,160),(3,272),(0,576)]),.base (.forbidden [(1,160),(3,272),(2,576)])]
private theorem ok8360 : sourceBatch canon pool i pins db 8360 t8360=true := by decide +kernel
theorem src8368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8368 := sourceExtend h (src8360 h) ok8360
private def t8368 : Array Src := #[.base (.forbidden [(2,160),(0,272),(1,576)]),.base (.forbidden [(2,160),(0,272),(3,576)]),.base (.forbidden [(2,160),(1,272),(0,576)]),.base (.forbidden [(2,160),(1,272),(3,576)]),.base (.forbidden [(2,160),(3,272),(0,576)]),.base (.forbidden [(2,160),(3,272),(1,576)]),.base (.forbidden [(3,160),(0,272),(1,576)]),.base (.forbidden [(3,160),(0,272),(2,576)])]
private theorem ok8368 : sourceBatch canon pool i pins db 8368 t8368=true := by decide +kernel
theorem src8376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8376 := sourceExtend h (src8368 h) ok8368
private def t8376 : Array Src := #[.base (.forbidden [(3,160),(1,272),(0,576)]),.base (.forbidden [(3,160),(1,272),(2,576)]),.base (.forbidden [(3,160),(2,272),(1,576)]),.base (.forbidden [(0,160),(1,320),(3,513)]),.base (.forbidden [(0,160),(3,320),(1,513)]),.base (.forbidden [(0,160),(3,320),(2,513)]),.base (.forbidden [(1,160),(0,320),(2,513)]),.base (.forbidden [(1,160),(0,320),(3,513)])]
private theorem ok8376 : sourceBatch canon pool i pins db 8376 t8376=true := by decide +kernel
theorem src8384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8384 := sourceExtend h (src8376 h) ok8376
end FiveSorted
