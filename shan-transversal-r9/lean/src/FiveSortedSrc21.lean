import FiveSortedSrc20

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1344 : Array Src := #[.base (.forbidden [(3,13),(0,130),(1,320)]),.base (.forbidden [(3,13),(0,130),(2,320)]),.base (.forbidden [(3,13),(1,130),(0,320)]),.base (.forbidden [(3,13),(1,130),(2,320)]),.base (.forbidden [(1,13),(0,130),(2,528)]),.base (.forbidden [(2,13),(0,130),(1,528)]),.base (.forbidden [(2,13),(0,130),(3,528)]),.base (.forbidden [(2,13),(1,130),(0,528)])]
private theorem ok1344 : sourceBatch canon pool i pins db 1344 t1344=true := by decide +kernel
theorem src1352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1352 := sourceExtend h (src1344 h) ok1344
private def t1352 : Array Src := #[.base (.forbidden [(2,13),(1,130),(3,528)]),.base (.forbidden [(3,13),(0,130),(1,528)]),.base (.forbidden [(3,13),(0,130),(2,528)]),.base (.forbidden [(3,13),(1,130),(0,528)]),.base (.forbidden [(3,13),(1,130),(2,528)]),.base (.forbidden [(1,13),(0,130),(2,544)]),.base (.forbidden [(1,13),(0,130),(3,544)]),.base (.forbidden [(2,13),(0,130),(1,544)])]
private theorem ok1352 : sourceBatch canon pool i pins db 1352 t1352=true := by decide +kernel
theorem src1360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1360 := sourceExtend h (src1352 h) ok1352
private def t1360 : Array Src := #[.base (.forbidden [(2,13),(0,130),(3,544)]),.base (.forbidden [(2,13),(1,130),(0,544)]),.base (.forbidden [(2,13),(1,130),(3,544)]),.base (.forbidden [(3,13),(0,130),(1,544)]),.base (.forbidden [(3,13),(0,130),(2,544)]),.base (.forbidden [(3,13),(1,130),(0,544)]),.base (.forbidden [(3,13),(1,130),(2,544)]),.base (.forbidden [(1,13),(0,130),(2,576)])]
private theorem ok1360 : sourceBatch canon pool i pins db 1360 t1360=true := by decide +kernel
theorem src1368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1368 := sourceExtend h (src1360 h) ok1360
private def t1368 : Array Src := #[.base (.forbidden [(1,13),(0,130),(3,576)]),.base (.forbidden [(2,13),(0,130),(1,576)]),.base (.forbidden [(2,13),(0,130),(3,576)]),.base (.forbidden [(2,13),(1,130),(0,576)]),.base (.forbidden [(2,13),(1,130),(3,576)]),.base (.forbidden [(3,13),(0,130),(1,576)]),.base (.forbidden [(3,13),(0,130),(2,576)]),.base (.forbidden [(3,13),(1,130),(0,576)])]
private theorem ok1368 : sourceBatch canon pool i pins db 1368 t1368=true := by decide +kernel
theorem src1376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1376 := sourceExtend h (src1368 h) ok1368
private def t1376 : Array Src := #[.base (.forbidden [(3,13),(1,130),(2,576)]),.base (.forbidden [(0,13),(1,130),(3,768)]),.base (.forbidden [(1,13),(0,130),(2,768)]),.base (.forbidden [(1,13),(0,130),(3,768)]),.base (.forbidden [(2,13),(0,130),(1,768)]),.base (.forbidden [(2,13),(0,130),(3,768)]),.base (.forbidden [(2,13),(1,130),(0,768)]),.base (.forbidden [(2,13),(1,130),(3,768)])]
private theorem ok1376 : sourceBatch canon pool i pins db 1376 t1376=true := by decide +kernel
theorem src1384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1384 := sourceExtend h (src1376 h) ok1376
private def t1384 : Array Src := #[.base (.forbidden [(3,13),(0,130),(1,768)]),.base (.forbidden [(3,13),(0,130),(2,768)]),.base (.forbidden [(3,13),(1,130),(0,768)]),.base (.forbidden [(3,13),(1,130),(2,768)]),.base (.forbidden [(0,13),(1,144),(2,258)]),.base (.forbidden [(0,13),(1,144),(3,258)]),.base (.forbidden [(0,13),(2,144),(1,258)]),.base (.forbidden [(0,13),(2,144),(3,258)])]
private theorem ok1384 : sourceBatch canon pool i pins db 1384 t1384=true := by decide +kernel
theorem src1392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1392 := sourceExtend h (src1384 h) ok1384
private def t1392 : Array Src := #[.base (.forbidden [(0,13),(3,144),(1,258)]),.base (.forbidden [(1,13),(2,144),(0,258)]),.base (.forbidden [(1,13),(3,144),(2,258)]),.base (.forbidden [(2,13),(1,144),(0,258)]),.base (.forbidden [(2,13),(1,144),(3,258)]),.base (.forbidden [(3,13),(0,144),(1,258)]),.base (.forbidden [(3,13),(1,144),(0,258)]),.base (.forbidden [(3,13),(1,144),(2,258)])]
private theorem ok1392 : sourceBatch canon pool i pins db 1392 t1392=true := by decide +kernel
theorem src1400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1400 := sourceExtend h (src1392 h) ok1392
private def t1400 : Array Src := #[.base (.forbidden [(3,13),(2,144),(0,258)]),.base (.forbidden [(3,13),(2,144),(1,258)]),.base (.forbidden [(0,13),(1,144),(2,288)]),.base (.forbidden [(0,13),(1,144),(3,288)]),.base (.forbidden [(0,13),(2,144),(1,288)]),.base (.forbidden [(0,13),(2,144),(3,288)]),.base (.forbidden [(0,13),(3,144),(1,288)]),.base (.forbidden [(0,13),(3,144),(2,288)])]
private theorem ok1400 : sourceBatch canon pool i pins db 1400 t1400=true := by decide +kernel
theorem src1408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1408 := sourceExtend h (src1400 h) ok1400
end FiveSorted
