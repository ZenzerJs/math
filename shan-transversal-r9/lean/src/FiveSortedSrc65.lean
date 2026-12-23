import FiveSortedSrc64

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4160 : Array Src := #[.base (.forbidden [(2,49),(0,72),(1,768)]),.base (.forbidden [(2,49),(0,72),(3,768)]),.base (.forbidden [(2,49),(1,72),(0,768)]),.base (.forbidden [(2,49),(3,72),(0,768)]),.base (.forbidden [(2,49),(3,72),(1,768)]),.base (.forbidden [(3,49),(0,72),(1,768)]),.base (.forbidden [(3,49),(0,72),(2,768)]),.base (.forbidden [(3,49),(1,72),(0,768)])]
private theorem ok4160 : sourceBatch canon pool i pins db 4160 t4160=true := by decide +kernel
theorem src4168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4168 := sourceExtend h (src4160 h) ok4160
private def t4168 : Array Src := #[.base (.forbidden [(3,49),(1,72),(2,768)]),.base (.forbidden [(3,49),(2,72),(0,768)]),.base (.forbidden [(3,49),(2,72),(1,768)]),.base (.forbidden [(1,49),(0,130),(3,260)]),.base (.forbidden [(2,49),(0,130),(1,260)]),.base (.forbidden [(2,49),(0,130),(3,260)]),.base (.forbidden [(2,49),(1,130),(3,260)]),.base (.forbidden [(3,49),(0,130),(1,260)])]
private theorem ok4168 : sourceBatch canon pool i pins db 4168 t4168=true := by decide +kernel
theorem src4176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4176 := sourceExtend h (src4168 h) ok4168
private def t4176 : Array Src := #[.base (.forbidden [(3,49),(0,130),(2,260)]),.base (.forbidden [(3,49),(1,130),(0,260)]),.base (.forbidden [(3,49),(1,130),(2,260)]),.base (.forbidden [(1,49),(0,130),(2,264)]),.base (.forbidden [(1,49),(0,130),(3,264)]),.base (.forbidden [(2,49),(0,130),(1,264)]),.base (.forbidden [(2,49),(0,130),(3,264)]),.base (.forbidden [(2,49),(1,130),(0,264)])]
private theorem ok4176 : sourceBatch canon pool i pins db 4176 t4176=true := by decide +kernel
theorem src4184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4184 := sourceExtend h (src4176 h) ok4176
private def t4184 : Array Src := #[.base (.forbidden [(2,49),(1,130),(3,264)]),.base (.forbidden [(3,49),(0,130),(1,264)]),.base (.forbidden [(3,49),(0,130),(2,264)]),.base (.forbidden [(3,49),(1,130),(0,264)]),.base (.forbidden [(3,49),(1,130),(2,264)]),.base (.forbidden [(0,49),(1,130),(2,320)]),.base (.forbidden [(0,49),(1,130),(3,320)]),.base (.forbidden [(1,49),(0,130),(2,320)])]
private theorem ok4184 : sourceBatch canon pool i pins db 4184 t4184=true := by decide +kernel
theorem src4192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4192 := sourceExtend h (src4184 h) ok4184
private def t4192 : Array Src := #[.base (.forbidden [(1,49),(0,130),(3,320)]),.base (.forbidden [(2,49),(0,130),(1,320)]),.base (.forbidden [(2,49),(0,130),(3,320)]),.base (.forbidden [(2,49),(1,130),(0,320)]),.base (.forbidden [(2,49),(1,130),(3,320)]),.base (.forbidden [(3,49),(0,130),(1,320)]),.base (.forbidden [(3,49),(0,130),(2,320)]),.base (.forbidden [(3,49),(1,130),(0,320)])]
private theorem ok4192 : sourceBatch canon pool i pins db 4192 t4192=true := by decide +kernel
theorem src4200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4200 := sourceExtend h (src4192 h) ok4192
private def t4200 : Array Src := #[.base (.forbidden [(3,49),(1,130),(2,320)]),.base (.forbidden [(0,49),(1,130),(2,516)]),.base (.forbidden [(1,49),(0,130),(2,516)]),.base (.forbidden [(1,49),(0,130),(3,516)]),.base (.forbidden [(2,49),(0,130),(1,516)]),.base (.forbidden [(2,49),(0,130),(3,516)]),.base (.forbidden [(2,49),(1,130),(0,516)]),.base (.forbidden [(2,49),(1,130),(3,516)])]
private theorem ok4200 : sourceBatch canon pool i pins db 4200 t4200=true := by decide +kernel
theorem src4208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4208 := sourceExtend h (src4200 h) ok4200
private def t4208 : Array Src := #[.base (.forbidden [(3,49),(0,130),(1,516)]),.base (.forbidden [(3,49),(0,130),(2,516)]),.base (.forbidden [(3,49),(1,130),(0,516)]),.base (.forbidden [(3,49),(1,130),(2,516)]),.base (.forbidden [(1,49),(0,130),(2,520)]),.base (.forbidden [(1,49),(0,130),(3,520)]),.base (.forbidden [(2,49),(0,130),(1,520)]),.base (.forbidden [(2,49),(0,130),(3,520)])]
private theorem ok4208 : sourceBatch canon pool i pins db 4208 t4208=true := by decide +kernel
theorem src4216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4216 := sourceExtend h (src4208 h) ok4208
private def t4216 : Array Src := #[.base (.forbidden [(2,49),(1,130),(0,520)]),.base (.forbidden [(2,49),(1,130),(3,520)]),.base (.forbidden [(3,49),(0,130),(1,520)]),.base (.forbidden [(3,49),(0,130),(2,520)]),.base (.forbidden [(3,49),(1,130),(0,520)]),.base (.forbidden [(3,49),(1,130),(2,520)]),.base (.forbidden [(0,49),(1,130),(2,576)]),.base (.forbidden [(0,49),(1,130),(3,576)])]
private theorem ok4216 : sourceBatch canon pool i pins db 4216 t4216=true := by decide +kernel
theorem src4224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4224 := sourceExtend h (src4216 h) ok4216
end FiveSorted
