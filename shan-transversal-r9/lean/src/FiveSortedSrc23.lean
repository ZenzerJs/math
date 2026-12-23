import FiveSortedSrc22

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1472 : Array Src := #[.base (.forbidden [(3,13),(0,144),(2,576)]),.base (.forbidden [(3,13),(1,144),(0,576)]),.base (.forbidden [(3,13),(1,144),(2,576)]),.base (.forbidden [(3,13),(2,144),(0,576)]),.base (.forbidden [(3,13),(2,144),(1,576)]),.base (.forbidden [(0,13),(1,144),(2,768)]),.base (.forbidden [(0,13),(1,144),(3,768)]),.base (.forbidden [(0,13),(2,144),(1,768)])]
private theorem ok1472 : sourceBatch canon pool i pins db 1472 t1472=true := by decide +kernel
theorem src1480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1480 := sourceExtend h (src1472 h) ok1472
private def t1480 : Array Src := #[.base (.forbidden [(0,13),(2,144),(3,768)]),.base (.forbidden [(0,13),(3,144),(1,768)]),.base (.forbidden [(1,13),(0,144),(2,768)]),.base (.forbidden [(1,13),(2,144),(0,768)]),.base (.forbidden [(1,13),(2,144),(3,768)]),.base (.forbidden [(2,13),(0,144),(1,768)]),.base (.forbidden [(2,13),(1,144),(0,768)]),.base (.forbidden [(2,13),(1,144),(3,768)])]
private theorem ok1480 : sourceBatch canon pool i pins db 1480 t1480=true := by decide +kernel
theorem src1488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1488 := sourceExtend h (src1480 h) ok1480
private def t1488 : Array Src := #[.base (.forbidden [(3,13),(0,144),(1,768)]),.base (.forbidden [(3,13),(1,144),(0,768)]),.base (.forbidden [(3,13),(1,144),(2,768)]),.base (.forbidden [(3,13),(2,144),(0,768)]),.base (.forbidden [(3,13),(2,144),(1,768)]),.base (.forbidden [(0,13),(1,160),(2,258)]),.base (.forbidden [(0,13),(1,160),(3,258)]),.base (.forbidden [(0,13),(2,160),(1,258)])]
private theorem ok1488 : sourceBatch canon pool i pins db 1488 t1488=true := by decide +kernel
theorem src1496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1496 := sourceExtend h (src1488 h) ok1488
private def t1496 : Array Src := #[.base (.forbidden [(0,13),(2,160),(3,258)]),.base (.forbidden [(0,13),(3,160),(1,258)]),.base (.forbidden [(0,13),(3,160),(2,258)]),.base (.forbidden [(1,13),(0,160),(3,258)]),.base (.forbidden [(1,13),(2,160),(0,258)]),.base (.forbidden [(1,13),(2,160),(3,258)]),.base (.forbidden [(2,13),(1,160),(0,258)]),.base (.forbidden [(2,13),(1,160),(3,258)])]
private theorem ok1496 : sourceBatch canon pool i pins db 1496 t1496=true := by decide +kernel
theorem src1504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1504 := sourceExtend h (src1496 h) ok1496
private def t1504 : Array Src := #[.base (.forbidden [(2,13),(3,160),(0,258)]),.base (.forbidden [(2,13),(3,160),(1,258)]),.base (.forbidden [(3,13),(1,160),(0,258)]),.base (.forbidden [(3,13),(1,160),(2,258)]),.base (.forbidden [(3,13),(2,160),(0,258)]),.base (.forbidden [(3,13),(2,160),(1,258)]),.base (.forbidden [(0,13),(1,160),(2,272)]),.base (.forbidden [(0,13),(1,160),(3,272)])]
private theorem ok1504 : sourceBatch canon pool i pins db 1504 t1504=true := by decide +kernel
theorem src1512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1512 := sourceExtend h (src1504 h) ok1504
private def t1512 : Array Src := #[.base (.forbidden [(0,13),(2,160),(1,272)]),.base (.forbidden [(0,13),(2,160),(3,272)]),.base (.forbidden [(0,13),(3,160),(1,272)]),.base (.forbidden [(0,13),(3,160),(2,272)]),.base (.forbidden [(1,13),(0,160),(3,272)]),.base (.forbidden [(1,13),(2,160),(0,272)]),.base (.forbidden [(1,13),(2,160),(3,272)]),.base (.forbidden [(2,13),(1,160),(0,272)])]
private theorem ok1512 : sourceBatch canon pool i pins db 1512 t1512=true := by decide +kernel
theorem src1520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1520 := sourceExtend h (src1512 h) ok1512
private def t1520 : Array Src := #[.base (.forbidden [(2,13),(1,160),(3,272)]),.base (.forbidden [(3,13),(0,160),(1,272)]),.base (.forbidden [(3,13),(1,160),(0,272)]),.base (.forbidden [(3,13),(1,160),(2,272)]),.base (.forbidden [(3,13),(2,160),(0,272)]),.base (.forbidden [(3,13),(2,160),(1,272)]),.base (.forbidden [(0,13),(1,160),(2,320)]),.base (.forbidden [(0,13),(1,160),(3,320)])]
private theorem ok1520 : sourceBatch canon pool i pins db 1520 t1520=true := by decide +kernel
theorem src1528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1528 := sourceExtend h (src1520 h) ok1520
private def t1528 : Array Src := #[.base (.forbidden [(0,13),(2,160),(1,320)]),.base (.forbidden [(0,13),(2,160),(3,320)]),.base (.forbidden [(0,13),(3,160),(1,320)]),.base (.forbidden [(0,13),(3,160),(2,320)]),.base (.forbidden [(1,13),(0,160),(3,320)]),.base (.forbidden [(1,13),(2,160),(0,320)]),.base (.forbidden [(1,13),(3,160),(0,320)]),.base (.forbidden [(2,13),(0,160),(3,320)])]
private theorem ok1528 : sourceBatch canon pool i pins db 1528 t1528=true := by decide +kernel
theorem src1536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1536 := sourceExtend h (src1528 h) ok1528
end FiveSorted
