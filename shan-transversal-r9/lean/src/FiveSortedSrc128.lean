import FiveSortedSrc127

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8192 : Array Src := #[.base (.forbidden [(1,160),(2,260),(3,520)]),.base (.forbidden [(1,160),(3,260),(0,520)]),.base (.forbidden [(1,160),(3,260),(2,520)]),.base (.forbidden [(2,160),(0,260),(1,520)]),.base (.forbidden [(2,160),(0,260),(3,520)]),.base (.forbidden [(2,160),(1,260),(0,520)]),.base (.forbidden [(2,160),(1,260),(3,520)]),.base (.forbidden [(2,160),(3,260),(0,520)])]
private theorem ok8192 : sourceBatch canon pool i pins db 8192 t8192=true := by decide +kernel
theorem src8200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8200 := sourceExtend h (src8192 h) ok8192
private def t8200 : Array Src := #[.base (.forbidden [(2,160),(3,260),(1,520)]),.base (.forbidden [(3,160),(0,260),(1,520)]),.base (.forbidden [(3,160),(0,260),(2,520)]),.base (.forbidden [(3,160),(1,260),(0,520)]),.base (.forbidden [(3,160),(1,260),(2,520)]),.base (.forbidden [(3,160),(2,260),(0,520)]),.base (.forbidden [(3,160),(2,260),(1,520)]),.base (.forbidden [(0,160),(3,260),(1,528)])]
private theorem ok8200 : sourceBatch canon pool i pins db 8200 t8200=true := by decide +kernel
theorem src8208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8208 := sourceExtend h (src8200 h) ok8200
private def t8208 : Array Src := #[.base (.forbidden [(1,160),(0,260),(2,528)]),.base (.forbidden [(1,160),(0,260),(3,528)]),.base (.forbidden [(1,160),(2,260),(0,528)]),.base (.forbidden [(1,160),(2,260),(3,528)]),.base (.forbidden [(1,160),(3,260),(0,528)]),.base (.forbidden [(1,160),(3,260),(2,528)]),.base (.forbidden [(2,160),(0,260),(1,528)]),.base (.forbidden [(2,160),(0,260),(3,528)])]
private theorem ok8208 : sourceBatch canon pool i pins db 8208 t8208=true := by decide +kernel
theorem src8216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8216 := sourceExtend h (src8208 h) ok8208
private def t8216 : Array Src := #[.base (.forbidden [(2,160),(1,260),(0,528)]),.base (.forbidden [(2,160),(1,260),(3,528)]),.base (.forbidden [(2,160),(3,260),(0,528)]),.base (.forbidden [(2,160),(3,260),(1,528)]),.base (.forbidden [(3,160),(0,260),(1,528)]),.base (.forbidden [(3,160),(0,260),(2,528)]),.base (.forbidden [(3,160),(1,260),(0,528)]),.base (.forbidden [(3,160),(1,260),(2,528)])]
private theorem ok8216 : sourceBatch canon pool i pins db 8216 t8216=true := by decide +kernel
theorem src8224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8224 := sourceExtend h (src8216 h) ok8216
private def t8224 : Array Src := #[.base (.forbidden [(3,160),(2,260),(0,528)]),.base (.forbidden [(0,160),(1,264),(2,513)]),.base (.forbidden [(0,160),(3,264),(1,513)]),.base (.forbidden [(0,160),(3,264),(2,513)]),.base (.forbidden [(1,160),(0,264),(2,513)]),.base (.forbidden [(1,160),(0,264),(3,513)]),.base (.forbidden [(1,160),(2,264),(0,513)]),.base (.forbidden [(1,160),(2,264),(3,513)])]
private theorem ok8224 : sourceBatch canon pool i pins db 8224 t8224=true := by decide +kernel
theorem src8232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8232 := sourceExtend h (src8224 h) ok8224
private def t8232 : Array Src := #[.base (.forbidden [(1,160),(3,264),(0,513)]),.base (.forbidden [(1,160),(3,264),(2,513)]),.base (.forbidden [(2,160),(0,264),(1,513)]),.base (.forbidden [(2,160),(0,264),(3,513)]),.base (.forbidden [(2,160),(1,264),(0,513)]),.base (.forbidden [(2,160),(1,264),(3,513)]),.base (.forbidden [(2,160),(3,264),(0,513)]),.base (.forbidden [(2,160),(3,264),(1,513)])]
private theorem ok8232 : sourceBatch canon pool i pins db 8232 t8232=true := by decide +kernel
theorem src8240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8240 := sourceExtend h (src8232 h) ok8232
private def t8240 : Array Src := #[.base (.forbidden [(3,160),(0,264),(1,513)]),.base (.forbidden [(3,160),(0,264),(2,513)]),.base (.forbidden [(3,160),(1,264),(2,513)]),.base (.forbidden [(3,160),(2,264),(0,513)]),.base (.forbidden [(3,160),(2,264),(1,513)]),.base (.forbidden [(0,160),(1,264),(2,516)]),.base (.forbidden [(0,160),(3,264),(1,516)]),.base (.forbidden [(0,160),(3,264),(2,516)])]
private theorem ok8240 : sourceBatch canon pool i pins db 8240 t8240=true := by decide +kernel
theorem src8248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8248 := sourceExtend h (src8240 h) ok8240
private def t8248 : Array Src := #[.base (.forbidden [(1,160),(0,264),(2,516)]),.base (.forbidden [(1,160),(0,264),(3,516)]),.base (.forbidden [(1,160),(2,264),(0,516)]),.base (.forbidden [(1,160),(2,264),(3,516)]),.base (.forbidden [(1,160),(3,264),(0,516)]),.base (.forbidden [(1,160),(3,264),(2,516)]),.base (.forbidden [(2,160),(0,264),(1,516)]),.base (.forbidden [(2,160),(0,264),(3,516)])]
private theorem ok8248 : sourceBatch canon pool i pins db 8248 t8248=true := by decide +kernel
theorem src8256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8256 := sourceExtend h (src8248 h) ok8248
end FiveSorted
