import FiveSortedSrc19

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1280 : Array Src := #[.base (.forbidden [(3,13),(0,96),(2,384)]),.base (.forbidden [(3,13),(1,96),(2,384)]),.base (.forbidden [(0,13),(3,96),(1,514)]),.base (.forbidden [(1,13),(0,96),(2,514)]),.base (.forbidden [(1,13),(2,96),(3,514)]),.base (.forbidden [(2,13),(3,96),(0,514)]),.base (.forbidden [(2,13),(3,96),(1,514)]),.base (.forbidden [(3,13),(1,96),(0,514)])]
private theorem ok1280 : sourceBatch canon pool i pins db 1280 t1280=true := by decide +kernel
theorem src1288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1288 := sourceExtend h (src1280 h) ok1280
private def t1288 : Array Src := #[.base (.forbidden [(0,13),(3,96),(1,528)]),.base (.forbidden [(1,13),(0,96),(2,528)]),.base (.forbidden [(1,13),(3,96),(2,528)]),.base (.forbidden [(2,13),(1,96),(0,528)]),.base (.forbidden [(2,13),(3,96),(0,528)]),.base (.forbidden [(2,13),(3,96),(1,528)]),.base (.forbidden [(3,13),(0,96),(1,528)]),.base (.forbidden [(3,13),(0,96),(2,528)])]
private theorem ok1288 : sourceBatch canon pool i pins db 1288 t1288=true := by decide +kernel
theorem src1296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1296 := sourceExtend h (src1288 h) ok1288
private def t1296 : Array Src := #[.base (.forbidden [(3,13),(1,96),(0,528)]),.base (.forbidden [(3,13),(1,96),(2,528)]),.base (.forbidden [(3,13),(2,96),(0,528)]),.base (.forbidden [(0,13),(1,96),(3,640)]),.base (.forbidden [(0,13),(2,96),(3,640)]),.base (.forbidden [(1,13),(0,96),(3,640)]),.base (.forbidden [(1,13),(2,96),(3,640)]),.base (.forbidden [(2,13),(0,96),(3,640)])]
private theorem ok1296 : sourceBatch canon pool i pins db 1296 t1296=true := by decide +kernel
theorem src1304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1304 := sourceExtend h (src1296 h) ok1296
private def t1304 : Array Src := #[.base (.forbidden [(2,13),(1,96),(3,640)]),.base (.forbidden [(1,13),(2,96),(0,768)]),.base (.forbidden [(1,13),(3,96),(0,768)]),.base (.forbidden [(1,13),(3,96),(2,768)]),.base (.forbidden [(2,13),(0,96),(1,768)]),.base (.forbidden [(2,13),(1,96),(0,768)]),.base (.forbidden [(2,13),(3,96),(0,768)]),.base (.forbidden [(2,13),(3,96),(1,768)])]
private theorem ok1304 : sourceBatch canon pool i pins db 1304 t1304=true := by decide +kernel
theorem src1312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1312 := sourceExtend h (src1304 h) ok1304
private def t1312 : Array Src := #[.base (.forbidden [(3,13),(0,96),(1,768)]),.base (.forbidden [(3,13),(0,96),(2,768)]),.base (.forbidden [(3,13),(1,96),(0,768)]),.base (.forbidden [(3,13),(1,96),(2,768)]),.base (.forbidden [(3,13),(2,96),(0,768)]),.base (.forbidden [(3,13),(2,96),(1,768)]),.base (.forbidden [(1,13),(0,130),(3,272)]),.base (.forbidden [(2,13),(0,130),(1,272)])]
private theorem ok1312 : sourceBatch canon pool i pins db 1312 t1312=true := by decide +kernel
theorem src1320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1320 := sourceExtend h (src1312 h) ok1312
private def t1320 : Array Src := #[.base (.forbidden [(2,13),(0,130),(3,272)]),.base (.forbidden [(2,13),(1,130),(0,272)]),.base (.forbidden [(2,13),(1,130),(3,272)]),.base (.forbidden [(3,13),(0,130),(1,272)]),.base (.forbidden [(3,13),(0,130),(2,272)]),.base (.forbidden [(3,13),(1,130),(0,272)]),.base (.forbidden [(3,13),(1,130),(2,272)]),.base (.forbidden [(1,13),(0,130),(2,288)])]
private theorem ok1320 : sourceBatch canon pool i pins db 1320 t1320=true := by decide +kernel
theorem src1328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1328 := sourceExtend h (src1320 h) ok1320
private def t1328 : Array Src := #[.base (.forbidden [(1,13),(0,130),(3,288)]),.base (.forbidden [(2,13),(0,130),(1,288)]),.base (.forbidden [(2,13),(0,130),(3,288)]),.base (.forbidden [(2,13),(1,130),(0,288)]),.base (.forbidden [(2,13),(1,130),(3,288)]),.base (.forbidden [(3,13),(0,130),(1,288)]),.base (.forbidden [(3,13),(0,130),(2,288)]),.base (.forbidden [(3,13),(1,130),(0,288)])]
private theorem ok1328 : sourceBatch canon pool i pins db 1328 t1328=true := by decide +kernel
theorem src1336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1336 := sourceExtend h (src1328 h) ok1328
private def t1336 : Array Src := #[.base (.forbidden [(3,13),(1,130),(2,288)]),.base (.forbidden [(0,13),(1,130),(3,320)]),.base (.forbidden [(1,13),(0,130),(2,320)]),.base (.forbidden [(1,13),(0,130),(3,320)]),.base (.forbidden [(2,13),(0,130),(1,320)]),.base (.forbidden [(2,13),(0,130),(3,320)]),.base (.forbidden [(2,13),(1,130),(0,320)]),.base (.forbidden [(2,13),(1,130),(3,320)])]
private theorem ok1336 : sourceBatch canon pool i pins db 1336 t1336=true := by decide +kernel
theorem src1344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1344 := sourceExtend h (src1336 h) ok1336
end FiveSorted
