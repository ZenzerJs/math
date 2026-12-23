import FiveSortedSrc128

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8256 : Array Src := #[.base (.forbidden [(2,160),(1,264),(0,516)]),.base (.forbidden [(2,160),(1,264),(3,516)]),.base (.forbidden [(2,160),(3,264),(0,516)]),.base (.forbidden [(2,160),(3,264),(1,516)]),.base (.forbidden [(3,160),(0,264),(1,516)]),.base (.forbidden [(3,160),(0,264),(2,516)]),.base (.forbidden [(3,160),(1,264),(2,516)]),.base (.forbidden [(3,160),(2,264),(0,516)])]
private theorem ok8256 : sourceBatch canon pool i pins db 8256 t8256=true := by decide +kernel
theorem src8264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8264 := sourceExtend h (src8256 h) ok8256
private def t8264 : Array Src := #[.base (.forbidden [(3,160),(2,264),(1,516)]),.base (.forbidden [(0,160),(1,264),(2,528)]),.base (.forbidden [(0,160),(3,264),(2,528)]),.base (.forbidden [(1,160),(0,264),(2,528)]),.base (.forbidden [(1,160),(0,264),(3,528)]),.base (.forbidden [(1,160),(2,264),(0,528)]),.base (.forbidden [(1,160),(2,264),(3,528)]),.base (.forbidden [(1,160),(3,264),(0,528)])]
private theorem ok8264 : sourceBatch canon pool i pins db 8264 t8264=true := by decide +kernel
theorem src8272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8272 := sourceExtend h (src8264 h) ok8264
private def t8272 : Array Src := #[.base (.forbidden [(1,160),(3,264),(2,528)]),.base (.forbidden [(2,160),(0,264),(1,528)]),.base (.forbidden [(2,160),(0,264),(3,528)]),.base (.forbidden [(2,160),(1,264),(0,528)]),.base (.forbidden [(2,160),(1,264),(3,528)]),.base (.forbidden [(2,160),(3,264),(0,528)]),.base (.forbidden [(2,160),(3,264),(1,528)]),.base (.forbidden [(3,160),(0,264),(1,528)])]
private theorem ok8272 : sourceBatch canon pool i pins db 8272 t8272=true := by decide +kernel
theorem src8280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8280 := sourceExtend h (src8272 h) ok8272
private def t8280 : Array Src := #[.base (.forbidden [(3,160),(0,264),(2,528)]),.base (.forbidden [(3,160),(1,264),(0,528)]),.base (.forbidden [(3,160),(1,264),(2,528)]),.base (.forbidden [(3,160),(2,264),(0,528)]),.base (.forbidden [(3,160),(2,264),(1,528)]),.base (.forbidden [(0,160),(1,264),(2,576)]),.base (.forbidden [(0,160),(2,264),(3,576)]),.base (.forbidden [(0,160),(3,264),(2,576)])]
private theorem ok8280 : sourceBatch canon pool i pins db 8280 t8280=true := by decide +kernel
theorem src8288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8288 := sourceExtend h (src8280 h) ok8280
private def t8288 : Array Src := #[.base (.forbidden [(1,160),(0,264),(2,576)]),.base (.forbidden [(1,160),(0,264),(3,576)]),.base (.forbidden [(1,160),(2,264),(0,576)]),.base (.forbidden [(1,160),(2,264),(3,576)]),.base (.forbidden [(1,160),(3,264),(0,576)]),.base (.forbidden [(1,160),(3,264),(2,576)]),.base (.forbidden [(2,160),(0,264),(1,576)]),.base (.forbidden [(2,160),(0,264),(3,576)])]
private theorem ok8288 : sourceBatch canon pool i pins db 8288 t8288=true := by decide +kernel
theorem src8296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8296 := sourceExtend h (src8288 h) ok8288
private def t8296 : Array Src := #[.base (.forbidden [(2,160),(1,264),(0,576)]),.base (.forbidden [(2,160),(1,264),(3,576)]),.base (.forbidden [(2,160),(3,264),(0,576)]),.base (.forbidden [(2,160),(3,264),(1,576)]),.base (.forbidden [(3,160),(0,264),(1,576)]),.base (.forbidden [(3,160),(0,264),(2,576)]),.base (.forbidden [(3,160),(1,264),(0,576)]),.base (.forbidden [(3,160),(1,264),(2,576)])]
private theorem ok8296 : sourceBatch canon pool i pins db 8296 t8296=true := by decide +kernel
theorem src8304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8304 := sourceExtend h (src8296 h) ok8296
private def t8304 : Array Src := #[.base (.forbidden [(3,160),(2,264),(0,576)]),.base (.forbidden [(3,160),(2,264),(1,576)]),.base (.forbidden [(1,160),(0,272),(2,514)]),.base (.forbidden [(1,160),(0,272),(3,514)]),.base (.forbidden [(1,160),(2,272),(0,514)]),.base (.forbidden [(1,160),(2,272),(3,514)]),.base (.forbidden [(1,160),(3,272),(0,514)]),.base (.forbidden [(1,160),(3,272),(2,514)])]
private theorem ok8304 : sourceBatch canon pool i pins db 8304 t8304=true := by decide +kernel
theorem src8312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8312 := sourceExtend h (src8304 h) ok8304
private def t8312 : Array Src := #[.base (.forbidden [(2,160),(0,272),(1,514)]),.base (.forbidden [(2,160),(0,272),(3,514)]),.base (.forbidden [(2,160),(1,272),(0,514)]),.base (.forbidden [(2,160),(1,272),(3,514)]),.base (.forbidden [(2,160),(3,272),(0,514)]),.base (.forbidden [(2,160),(3,272),(1,514)]),.base (.forbidden [(3,160),(0,272),(1,514)]),.base (.forbidden [(3,160),(0,272),(2,514)])]
private theorem ok8312 : sourceBatch canon pool i pins db 8312 t8312=true := by decide +kernel
theorem src8320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8320 := sourceExtend h (src8312 h) ok8312
end FiveSorted
