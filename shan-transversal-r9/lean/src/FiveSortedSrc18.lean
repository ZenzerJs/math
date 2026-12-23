import FiveSortedSrc17

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1152 : Array Src := #[.base (.forbidden [(2,13),(3,80),(1,130)]),.base (.forbidden [(3,13),(0,80),(1,130)]),.base (.forbidden [(3,13),(1,80),(0,130)]),.base (.forbidden [(3,13),(2,80),(0,130)]),.base (.forbidden [(3,13),(2,80),(1,130)]),.base (.forbidden [(0,13),(1,80),(2,160)]),.base (.forbidden [(0,13),(1,80),(3,160)]),.base (.forbidden [(0,13),(2,80),(1,160)])]
private theorem ok1152 : sourceBatch canon pool i pins db 1152 t1152=true := by decide +kernel
theorem src1160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1160 := sourceExtend h (src1152 h) ok1152
private def t1160 : Array Src := #[.base (.forbidden [(0,13),(3,80),(1,160)]),.base (.forbidden [(0,13),(3,80),(2,160)]),.base (.forbidden [(1,13),(0,80),(2,160)]),.base (.forbidden [(1,13),(3,80),(2,160)]),.base (.forbidden [(2,13),(0,80),(1,160)]),.base (.forbidden [(2,13),(3,80),(1,160)]),.base (.forbidden [(3,13),(0,80),(1,160)]),.base (.forbidden [(3,13),(0,80),(2,160)])]
private theorem ok1160 : sourceBatch canon pool i pins db 1160 t1160=true := by decide +kernel
theorem src1168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1168 := sourceExtend h (src1160 h) ok1160
private def t1168 : Array Src := #[.base (.forbidden [(3,13),(1,80),(2,160)]),.base (.forbidden [(3,13),(2,80),(1,160)]),.base (.forbidden [(0,13),(3,80),(1,258)]),.base (.forbidden [(1,13),(3,80),(2,258)]),.base (.forbidden [(3,13),(0,80),(1,258)]),.base (.forbidden [(3,13),(0,80),(2,258)]),.base (.forbidden [(3,13),(1,80),(0,258)]),.base (.forbidden [(3,13),(1,80),(2,258)])]
private theorem ok1168 : sourceBatch canon pool i pins db 1168 t1168=true := by decide +kernel
theorem src1176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1176 := sourceExtend h (src1168 h) ok1168
private def t1176 : Array Src := #[.base (.forbidden [(0,13),(3,80),(1,288)]),.base (.forbidden [(0,13),(3,80),(2,288)]),.base (.forbidden [(1,13),(2,80),(3,288)]),.base (.forbidden [(1,13),(3,80),(0,288)]),.base (.forbidden [(2,13),(0,80),(1,288)]),.base (.forbidden [(2,13),(0,80),(3,288)]),.base (.forbidden [(2,13),(1,80),(0,288)]),.base (.forbidden [(2,13),(3,80),(0,288)])]
private theorem ok1176 : sourceBatch canon pool i pins db 1176 t1176=true := by decide +kernel
theorem src1184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1184 := sourceExtend h (src1176 h) ok1176
private def t1184 : Array Src := #[.base (.forbidden [(2,13),(3,80),(1,288)]),.base (.forbidden [(3,13),(0,80),(2,288)]),.base (.forbidden [(3,13),(2,80),(0,288)]),.base (.forbidden [(3,13),(2,80),(1,288)]),.base (.forbidden [(0,13),(1,80),(2,384)]),.base (.forbidden [(0,13),(1,80),(3,384)]),.base (.forbidden [(0,13),(2,80),(3,384)]),.base (.forbidden [(0,13),(3,80),(2,384)])]
private theorem ok1184 : sourceBatch canon pool i pins db 1184 t1184=true := by decide +kernel
theorem src1192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1192 := sourceExtend h (src1184 h) ok1184
private def t1192 : Array Src := #[.base (.forbidden [(1,13),(0,80),(2,384)]),.base (.forbidden [(1,13),(0,80),(3,384)]),.base (.forbidden [(1,13),(2,80),(3,384)]),.base (.forbidden [(1,13),(3,80),(2,384)]),.base (.forbidden [(2,13),(0,80),(3,384)]),.base (.forbidden [(2,13),(1,80),(3,384)]),.base (.forbidden [(3,13),(0,80),(2,384)]),.base (.forbidden [(3,13),(1,80),(2,384)])]
private theorem ok1192 : sourceBatch canon pool i pins db 1192 t1192=true := by decide +kernel
theorem src1200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1200 := sourceExtend h (src1192 h) ok1192
private def t1200 : Array Src := #[.base (.forbidden [(0,13),(3,80),(2,514)]),.base (.forbidden [(1,13),(2,80),(3,514)]),.base (.forbidden [(1,13),(3,80),(2,514)]),.base (.forbidden [(2,13),(3,80),(0,514)]),.base (.forbidden [(2,13),(3,80),(1,514)]),.base (.forbidden [(3,13),(1,80),(2,514)]),.base (.forbidden [(0,13),(1,80),(2,544)]),.base (.forbidden [(0,13),(3,80),(2,544)])]
private theorem ok1200 : sourceBatch canon pool i pins db 1200 t1200=true := by decide +kernel
theorem src1208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1208 := sourceExtend h (src1200 h) ok1200
private def t1208 : Array Src := #[.base (.forbidden [(1,13),(3,80),(2,544)]),.base (.forbidden [(2,13),(0,80),(3,544)]),.base (.forbidden [(2,13),(1,80),(0,544)]),.base (.forbidden [(2,13),(3,80),(1,544)]),.base (.forbidden [(3,13),(0,80),(1,544)]),.base (.forbidden [(3,13),(1,80),(2,544)]),.base (.forbidden [(0,13),(1,80),(3,640)]),.base (.forbidden [(0,13),(2,80),(3,640)])]
private theorem ok1208 : sourceBatch canon pool i pins db 1208 t1208=true := by decide +kernel
theorem src1216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1216 := sourceExtend h (src1208 h) ok1208
end FiveSorted
