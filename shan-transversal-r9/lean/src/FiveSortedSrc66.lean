import FiveSortedSrc65

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4224 : Array Src := #[.base (.forbidden [(1,49),(0,130),(2,576)]),.base (.forbidden [(1,49),(0,130),(3,576)]),.base (.forbidden [(2,49),(0,130),(1,576)]),.base (.forbidden [(2,49),(0,130),(3,576)]),.base (.forbidden [(2,49),(1,130),(0,576)]),.base (.forbidden [(2,49),(1,130),(3,576)]),.base (.forbidden [(3,49),(0,130),(1,576)]),.base (.forbidden [(3,49),(0,130),(2,576)])]
private theorem ok4224 : sourceBatch canon pool i pins db 4224 t4224=true := by decide +kernel
theorem src4232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4232 := sourceExtend h (src4224 h) ok4224
private def t4232 : Array Src := #[.base (.forbidden [(3,49),(1,130),(0,576)]),.base (.forbidden [(3,49),(1,130),(2,576)]),.base (.forbidden [(0,49),(1,130),(3,768)]),.base (.forbidden [(1,49),(0,130),(2,768)]),.base (.forbidden [(1,49),(0,130),(3,768)]),.base (.forbidden [(2,49),(0,130),(1,768)]),.base (.forbidden [(2,49),(0,130),(3,768)]),.base (.forbidden [(2,49),(1,130),(0,768)])]
private theorem ok4232 : sourceBatch canon pool i pins db 4232 t4232=true := by decide +kernel
theorem src4240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4240 := sourceExtend h (src4232 h) ok4232
private def t4240 : Array Src := #[.base (.forbidden [(2,49),(1,130),(3,768)]),.base (.forbidden [(3,49),(0,130),(1,768)]),.base (.forbidden [(3,49),(0,130),(2,768)]),.base (.forbidden [(3,49),(1,130),(0,768)]),.base (.forbidden [(3,49),(1,130),(2,768)]),.base (.forbidden [(0,49),(1,132),(3,258)]),.base (.forbidden [(1,49),(0,132),(2,258)]),.base (.forbidden [(1,49),(0,132),(3,258)])]
private theorem ok4240 : sourceBatch canon pool i pins db 4240 t4240=true := by decide +kernel
theorem src4248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4248 := sourceExtend h (src4240 h) ok4240
private def t4248 : Array Src := #[.base (.forbidden [(1,49),(2,132),(0,258)]),.base (.forbidden [(2,49),(0,132),(1,258)]),.base (.forbidden [(2,49),(0,132),(3,258)]),.base (.forbidden [(2,49),(1,132),(0,258)]),.base (.forbidden [(2,49),(1,132),(3,258)]),.base (.forbidden [(3,49),(0,132),(1,258)]),.base (.forbidden [(3,49),(0,132),(2,258)]),.base (.forbidden [(3,49),(1,132),(0,258)])]
private theorem ok4248 : sourceBatch canon pool i pins db 4248 t4248=true := by decide +kernel
theorem src4256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4256 := sourceExtend h (src4248 h) ok4248
private def t4256 : Array Src := #[.base (.forbidden [(3,49),(1,132),(2,258)]),.base (.forbidden [(3,49),(2,132),(0,258)]),.base (.forbidden [(0,49),(1,132),(2,264)]),.base (.forbidden [(0,49),(1,132),(3,264)]),.base (.forbidden [(1,49),(0,132),(2,264)]),.base (.forbidden [(1,49),(0,132),(3,264)]),.base (.forbidden [(1,49),(2,132),(0,264)]),.base (.forbidden [(1,49),(2,132),(3,264)])]
private theorem ok4256 : sourceBatch canon pool i pins db 4256 t4256=true := by decide +kernel
theorem src4264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4264 := sourceExtend h (src4256 h) ok4256
private def t4264 : Array Src := #[.base (.forbidden [(2,49),(0,132),(1,264)]),.base (.forbidden [(2,49),(0,132),(3,264)]),.base (.forbidden [(2,49),(1,132),(0,264)]),.base (.forbidden [(2,49),(1,132),(3,264)]),.base (.forbidden [(3,49),(0,132),(1,264)]),.base (.forbidden [(3,49),(0,132),(2,264)]),.base (.forbidden [(3,49),(1,132),(0,264)]),.base (.forbidden [(3,49),(1,132),(2,264)])]
private theorem ok4264 : sourceBatch canon pool i pins db 4264 t4264=true := by decide +kernel
theorem src4272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4272 := sourceExtend h (src4264 h) ok4264
private def t4272 : Array Src := #[.base (.forbidden [(3,49),(2,132),(0,264)]),.base (.forbidden [(3,49),(2,132),(1,264)]),.base (.forbidden [(0,49),(1,132),(2,320)]),.base (.forbidden [(1,49),(0,132),(2,320)]),.base (.forbidden [(1,49),(0,132),(3,320)]),.base (.forbidden [(1,49),(2,132),(0,320)]),.base (.forbidden [(2,49),(0,132),(1,320)]),.base (.forbidden [(2,49),(0,132),(3,320)])]
private theorem ok4272 : sourceBatch canon pool i pins db 4272 t4272=true := by decide +kernel
theorem src4280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4280 := sourceExtend h (src4272 h) ok4272
private def t4280 : Array Src := #[.base (.forbidden [(2,49),(1,132),(0,320)]),.base (.forbidden [(2,49),(1,132),(3,320)]),.base (.forbidden [(3,49),(0,132),(1,320)]),.base (.forbidden [(3,49),(0,132),(2,320)]),.base (.forbidden [(3,49),(1,132),(0,320)]),.base (.forbidden [(3,49),(1,132),(2,320)]),.base (.forbidden [(3,49),(2,132),(0,320)]),.base (.forbidden [(3,49),(2,132),(1,320)])]
private theorem ok4280 : sourceBatch canon pool i pins db 4280 t4280=true := by decide +kernel
theorem src4288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4288 := sourceExtend h (src4280 h) ok4280
end FiveSorted
