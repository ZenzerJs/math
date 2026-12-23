import FiveSortedSrc18

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1216 : Array Src := #[.base (.forbidden [(1,13),(0,80),(3,640)]),.base (.forbidden [(1,13),(2,80),(3,640)]),.base (.forbidden [(2,13),(0,80),(3,640)]),.base (.forbidden [(2,13),(1,80),(3,640)]),.base (.forbidden [(0,13),(3,80),(2,768)]),.base (.forbidden [(1,13),(3,80),(0,768)]),.base (.forbidden [(1,13),(3,80),(2,768)]),.base (.forbidden [(2,13),(0,80),(1,768)])]
private theorem ok1216 : sourceBatch canon pool i pins db 1216 t1216=true := by decide +kernel
theorem src1224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1224 := sourceExtend h (src1216 h) ok1216
private def t1224 : Array Src := #[.base (.forbidden [(2,13),(0,80),(3,768)]),.base (.forbidden [(2,13),(1,80),(0,768)]),.base (.forbidden [(2,13),(3,80),(0,768)]),.base (.forbidden [(2,13),(3,80),(1,768)]),.base (.forbidden [(3,13),(0,80),(1,768)]),.base (.forbidden [(3,13),(1,80),(0,768)]),.base (.forbidden [(3,13),(2,80),(0,768)]),.base (.forbidden [(3,13),(2,80),(1,768)])]
private theorem ok1224 : sourceBatch canon pool i pins db 1224 t1224=true := by decide +kernel
theorem src1232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1232 := sourceExtend h (src1224 h) ok1224
private def t1232 : Array Src := #[.base (.forbidden [(1,13),(2,96),(0,130)]),.base (.forbidden [(1,13),(3,96),(0,130)]),.base (.forbidden [(2,13),(0,96),(1,130)]),.base (.forbidden [(2,13),(1,96),(0,130)]),.base (.forbidden [(2,13),(3,96),(0,130)]),.base (.forbidden [(2,13),(3,96),(1,130)]),.base (.forbidden [(3,13),(0,96),(1,130)]),.base (.forbidden [(3,13),(1,96),(0,130)])]
private theorem ok1232 : sourceBatch canon pool i pins db 1232 t1232=true := by decide +kernel
theorem src1240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1240 := sourceExtend h (src1232 h) ok1232
private def t1240 : Array Src := #[.base (.forbidden [(3,13),(2,96),(0,130)]),.base (.forbidden [(3,13),(2,96),(1,130)]),.base (.forbidden [(0,13),(1,96),(2,144)]),.base (.forbidden [(0,13),(3,96),(1,144)]),.base (.forbidden [(0,13),(3,96),(2,144)]),.base (.forbidden [(1,13),(3,96),(2,144)]),.base (.forbidden [(2,13),(0,96),(1,144)]),.base (.forbidden [(2,13),(3,96),(1,144)])]
private theorem ok1240 : sourceBatch canon pool i pins db 1240 t1240=true := by decide +kernel
theorem src1248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1248 := sourceExtend h (src1240 h) ok1240
private def t1248 : Array Src := #[.base (.forbidden [(3,13),(0,96),(1,144)]),.base (.forbidden [(3,13),(0,96),(2,144)]),.base (.forbidden [(3,13),(1,96),(2,144)]),.base (.forbidden [(3,13),(2,96),(0,144)]),.base (.forbidden [(3,13),(2,96),(1,144)]),.base (.forbidden [(0,13),(3,96),(1,258)]),.base (.forbidden [(1,13),(0,96),(3,258)]),.base (.forbidden [(1,13),(2,96),(0,258)])]
private theorem ok1248 : sourceBatch canon pool i pins db 1248 t1248=true := by decide +kernel
theorem src1256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1256 := sourceExtend h (src1248 h) ok1248
private def t1256 : Array Src := #[.base (.forbidden [(2,13),(0,96),(1,258)]),.base (.forbidden [(2,13),(0,96),(3,258)]),.base (.forbidden [(2,13),(3,96),(1,258)]),.base (.forbidden [(3,13),(0,96),(1,258)]),.base (.forbidden [(3,13),(1,96),(0,258)]),.base (.forbidden [(0,13),(3,96),(1,272)]),.base (.forbidden [(1,13),(2,96),(3,272)]),.base (.forbidden [(1,13),(3,96),(2,272)])]
private theorem ok1256 : sourceBatch canon pool i pins db 1256 t1256=true := by decide +kernel
theorem src1264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1264 := sourceExtend h (src1256 h) ok1256
private def t1264 : Array Src := #[.base (.forbidden [(2,13),(0,96),(3,272)]),.base (.forbidden [(2,13),(1,96),(0,272)]),.base (.forbidden [(2,13),(1,96),(3,272)]),.base (.forbidden [(2,13),(3,96),(0,272)]),.base (.forbidden [(3,13),(0,96),(2,272)]),.base (.forbidden [(3,13),(1,96),(2,272)]),.base (.forbidden [(0,13),(1,96),(2,384)]),.base (.forbidden [(0,13),(1,96),(3,384)])]
private theorem ok1264 : sourceBatch canon pool i pins db 1264 t1264=true := by decide +kernel
theorem src1272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1272 := sourceExtend h (src1264 h) ok1264
private def t1272 : Array Src := #[.base (.forbidden [(0,13),(2,96),(3,384)]),.base (.forbidden [(0,13),(3,96),(2,384)]),.base (.forbidden [(1,13),(0,96),(2,384)]),.base (.forbidden [(1,13),(0,96),(3,384)]),.base (.forbidden [(1,13),(2,96),(3,384)]),.base (.forbidden [(1,13),(3,96),(2,384)]),.base (.forbidden [(2,13),(0,96),(3,384)]),.base (.forbidden [(2,13),(1,96),(3,384)])]
private theorem ok1272 : sourceBatch canon pool i pins db 1272 t1272=true := by decide +kernel
theorem src1280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1280 := sourceExtend h (src1272 h) ok1272
end FiveSorted
