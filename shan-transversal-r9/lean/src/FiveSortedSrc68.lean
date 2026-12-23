import FiveSortedSrc67

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4352 : Array Src := #[.base (.forbidden [(0,49),(2,136),(3,258)]),.base (.forbidden [(1,49),(2,136),(0,258)]),.base (.forbidden [(1,49),(2,136),(3,258)]),.base (.forbidden [(2,49),(0,136),(1,258)]),.base (.forbidden [(2,49),(0,136),(3,258)]),.base (.forbidden [(2,49),(1,136),(0,258)]),.base (.forbidden [(2,49),(1,136),(3,258)]),.base (.forbidden [(3,49),(0,136),(1,258)])]
private theorem ok4352 : sourceBatch canon pool i pins db 4352 t4352=true := by decide +kernel
theorem src4360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4360 := sourceExtend h (src4352 h) ok4352
private def t4360 : Array Src := #[.base (.forbidden [(3,49),(0,136),(2,258)]),.base (.forbidden [(3,49),(1,136),(0,258)]),.base (.forbidden [(3,49),(1,136),(2,258)]),.base (.forbidden [(3,49),(2,136),(0,258)]),.base (.forbidden [(3,49),(2,136),(1,258)]),.base (.forbidden [(0,49),(1,136),(2,260)]),.base (.forbidden [(0,49),(1,136),(3,260)]),.base (.forbidden [(0,49),(2,136),(3,260)])]
private theorem ok4360 : sourceBatch canon pool i pins db 4360 t4360=true := by decide +kernel
theorem src4368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4368 := sourceExtend h (src4360 h) ok4360
private def t4368 : Array Src := #[.base (.forbidden [(1,49),(2,136),(0,260)]),.base (.forbidden [(2,49),(0,136),(1,260)]),.base (.forbidden [(2,49),(0,136),(3,260)]),.base (.forbidden [(2,49),(1,136),(0,260)]),.base (.forbidden [(2,49),(1,136),(3,260)]),.base (.forbidden [(3,49),(0,136),(1,260)]),.base (.forbidden [(3,49),(0,136),(2,260)]),.base (.forbidden [(3,49),(1,136),(0,260)])]
private theorem ok4368 : sourceBatch canon pool i pins db 4368 t4368=true := by decide +kernel
theorem src4376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4376 := sourceExtend h (src4368 h) ok4368
private def t4376 : Array Src := #[.base (.forbidden [(3,49),(1,136),(2,260)]),.base (.forbidden [(3,49),(2,136),(0,260)]),.base (.forbidden [(0,49),(1,136),(2,320)]),.base (.forbidden [(0,49),(1,136),(3,320)]),.base (.forbidden [(1,49),(0,136),(3,320)]),.base (.forbidden [(1,49),(2,136),(0,320)]),.base (.forbidden [(2,49),(0,136),(1,320)]),.base (.forbidden [(2,49),(0,136),(3,320)])]
private theorem ok4376 : sourceBatch canon pool i pins db 4376 t4376=true := by decide +kernel
theorem src4384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4384 := sourceExtend h (src4376 h) ok4376
private def t4384 : Array Src := #[.base (.forbidden [(2,49),(1,136),(0,320)]),.base (.forbidden [(2,49),(1,136),(3,320)]),.base (.forbidden [(3,49),(0,136),(1,320)]),.base (.forbidden [(3,49),(0,136),(2,320)]),.base (.forbidden [(3,49),(1,136),(0,320)]),.base (.forbidden [(3,49),(1,136),(2,320)]),.base (.forbidden [(3,49),(2,136),(0,320)]),.base (.forbidden [(3,49),(2,136),(1,320)])]
private theorem ok4384 : sourceBatch canon pool i pins db 4384 t4384=true := by decide +kernel
theorem src4392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4392 := sourceExtend h (src4384 h) ok4384
private def t4392 : Array Src := #[.base (.forbidden [(0,49),(1,136),(2,514)]),.base (.forbidden [(0,49),(1,136),(3,514)]),.base (.forbidden [(0,49),(2,136),(3,514)]),.base (.forbidden [(1,49),(2,136),(0,514)]),.base (.forbidden [(1,49),(2,136),(3,514)]),.base (.forbidden [(2,49),(0,136),(1,514)]),.base (.forbidden [(2,49),(0,136),(3,514)]),.base (.forbidden [(2,49),(1,136),(0,514)])]
private theorem ok4392 : sourceBatch canon pool i pins db 4392 t4392=true := by decide +kernel
theorem src4400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4400 := sourceExtend h (src4392 h) ok4392
private def t4400 : Array Src := #[.base (.forbidden [(2,49),(3,136),(0,514)]),.base (.forbidden [(3,49),(0,136),(1,514)]),.base (.forbidden [(3,49),(0,136),(2,514)]),.base (.forbidden [(3,49),(1,136),(0,514)]),.base (.forbidden [(3,49),(1,136),(2,514)]),.base (.forbidden [(3,49),(2,136),(0,514)]),.base (.forbidden [(3,49),(2,136),(1,514)]),.base (.forbidden [(0,49),(1,136),(2,516)])]
private theorem ok4400 : sourceBatch canon pool i pins db 4400 t4400=true := by decide +kernel
theorem src4408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4408 := sourceExtend h (src4400 h) ok4400
private def t4408 : Array Src := #[.base (.forbidden [(0,49),(1,136),(3,516)]),.base (.forbidden [(0,49),(2,136),(3,516)]),.base (.forbidden [(1,49),(0,136),(2,516)]),.base (.forbidden [(1,49),(2,136),(0,516)]),.base (.forbidden [(1,49),(2,136),(3,516)]),.base (.forbidden [(1,49),(3,136),(2,516)]),.base (.forbidden [(2,49),(0,136),(1,516)]),.base (.forbidden [(2,49),(0,136),(3,516)])]
private theorem ok4408 : sourceBatch canon pool i pins db 4408 t4408=true := by decide +kernel
theorem src4416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4416 := sourceExtend h (src4408 h) ok4408
end FiveSorted
