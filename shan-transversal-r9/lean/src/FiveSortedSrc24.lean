import FiveSortedSrc23

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1536 : Array Src := #[.base (.forbidden [(2,13),(1,160),(0,320)]),.base (.forbidden [(2,13),(1,160),(3,320)]),.base (.forbidden [(3,13),(1,160),(0,320)]),.base (.forbidden [(3,13),(2,160),(0,320)]),.base (.forbidden [(3,13),(2,160),(1,320)]),.base (.forbidden [(0,13),(1,160),(2,514)]),.base (.forbidden [(0,13),(1,160),(3,514)]),.base (.forbidden [(0,13),(2,160),(1,514)])]
private theorem ok1536 : sourceBatch canon pool i pins db 1536 t1536=true := by decide +kernel
theorem src1544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1544 := sourceExtend h (src1536 h) ok1536
private def t1544 : Array Src := #[.base (.forbidden [(0,13),(2,160),(3,514)]),.base (.forbidden [(0,13),(3,160),(1,514)]),.base (.forbidden [(0,13),(3,160),(2,514)]),.base (.forbidden [(1,13),(0,160),(2,514)]),.base (.forbidden [(1,13),(2,160),(0,514)]),.base (.forbidden [(1,13),(2,160),(3,514)]),.base (.forbidden [(2,13),(1,160),(0,514)]),.base (.forbidden [(2,13),(1,160),(3,514)])]
private theorem ok1544 : sourceBatch canon pool i pins db 1544 t1544=true := by decide +kernel
theorem src1552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1552 := sourceExtend h (src1544 h) ok1544
private def t1552 : Array Src := #[.base (.forbidden [(2,13),(3,160),(0,514)]),.base (.forbidden [(3,13),(1,160),(0,514)]),.base (.forbidden [(3,13),(1,160),(2,514)]),.base (.forbidden [(3,13),(2,160),(0,514)]),.base (.forbidden [(3,13),(2,160),(1,514)]),.base (.forbidden [(0,13),(1,160),(2,528)]),.base (.forbidden [(0,13),(1,160),(3,528)]),.base (.forbidden [(0,13),(2,160),(1,528)])]
private theorem ok1552 : sourceBatch canon pool i pins db 1552 t1552=true := by decide +kernel
theorem src1560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1560 := sourceExtend h (src1552 h) ok1552
private def t1560 : Array Src := #[.base (.forbidden [(0,13),(2,160),(3,528)]),.base (.forbidden [(0,13),(3,160),(1,528)]),.base (.forbidden [(0,13),(3,160),(2,528)]),.base (.forbidden [(1,13),(2,160),(0,528)]),.base (.forbidden [(1,13),(2,160),(3,528)]),.base (.forbidden [(1,13),(3,160),(2,528)]),.base (.forbidden [(2,13),(0,160),(1,528)]),.base (.forbidden [(2,13),(1,160),(0,528)])]
private theorem ok1560 : sourceBatch canon pool i pins db 1560 t1560=true := by decide +kernel
theorem src1568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1568 := sourceExtend h (src1560 h) ok1560
private def t1568 : Array Src := #[.base (.forbidden [(2,13),(1,160),(3,528)]),.base (.forbidden [(2,13),(3,160),(0,528)]),.base (.forbidden [(3,13),(1,160),(0,528)]),.base (.forbidden [(3,13),(1,160),(2,528)]),.base (.forbidden [(3,13),(2,160),(0,528)]),.base (.forbidden [(3,13),(2,160),(1,528)]),.base (.forbidden [(0,13),(1,160),(2,576)]),.base (.forbidden [(0,13),(1,160),(3,576)])]
private theorem ok1568 : sourceBatch canon pool i pins db 1568 t1568=true := by decide +kernel
theorem src1576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1576 := sourceExtend h (src1568 h) ok1568
private def t1576 : Array Src := #[.base (.forbidden [(0,13),(2,160),(1,576)]),.base (.forbidden [(0,13),(2,160),(3,576)]),.base (.forbidden [(0,13),(3,160),(1,576)]),.base (.forbidden [(0,13),(3,160),(2,576)]),.base (.forbidden [(1,13),(0,160),(2,576)]),.base (.forbidden [(1,13),(2,160),(0,576)]),.base (.forbidden [(1,13),(2,160),(3,576)]),.base (.forbidden [(1,13),(3,160),(0,576)])]
private theorem ok1576 : sourceBatch canon pool i pins db 1576 t1576=true := by decide +kernel
theorem src1584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1584 := sourceExtend h (src1576 h) ok1576
private def t1584 : Array Src := #[.base (.forbidden [(1,13),(3,160),(2,576)]),.base (.forbidden [(2,13),(1,160),(0,576)]),.base (.forbidden [(2,13),(1,160),(3,576)]),.base (.forbidden [(3,13),(0,160),(2,576)]),.base (.forbidden [(3,13),(1,160),(0,576)]),.base (.forbidden [(3,13),(1,160),(2,576)]),.base (.forbidden [(3,13),(2,160),(0,576)]),.base (.forbidden [(3,13),(2,160),(1,576)])]
private theorem ok1584 : sourceBatch canon pool i pins db 1584 t1584=true := by decide +kernel
theorem src1592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1592 := sourceExtend h (src1584 h) ok1584
private def t1592 : Array Src := #[.base (.forbidden [(0,13),(1,160),(2,768)]),.base (.forbidden [(0,13),(2,160),(1,768)]),.base (.forbidden [(0,13),(2,160),(3,768)]),.base (.forbidden [(0,13),(3,160),(1,768)]),.base (.forbidden [(1,13),(2,160),(0,768)]),.base (.forbidden [(1,13),(2,160),(3,768)]),.base (.forbidden [(2,13),(0,160),(1,768)]),.base (.forbidden [(2,13),(1,160),(0,768)])]
private theorem ok1592 : sourceBatch canon pool i pins db 1592 t1592=true := by decide +kernel
theorem src1600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1600 := sourceExtend h (src1592 h) ok1592
end FiveSorted
