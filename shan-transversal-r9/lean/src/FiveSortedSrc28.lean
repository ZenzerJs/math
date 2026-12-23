import FiveSortedSrc27

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1792 : Array Src := #[.base (.forbidden [(3,13),(2,272),(1,576)]),.base (.forbidden [(0,13),(1,272),(3,640)]),.base (.forbidden [(0,13),(2,272),(3,640)]),.base (.forbidden [(1,13),(0,272),(3,640)]),.base (.forbidden [(1,13),(2,272),(3,640)]),.base (.forbidden [(2,13),(0,272),(3,640)]),.base (.forbidden [(2,13),(1,272),(3,640)]),.base (.forbidden [(0,13),(1,288),(3,514)])]
private theorem ok1792 : sourceBatch canon pool i pins db 1792 t1792=true := by decide +kernel
theorem src1800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1800 := sourceExtend h (src1792 h) ok1792
private def t1800 : Array Src := #[.base (.forbidden [(1,13),(0,288),(3,514)]),.base (.forbidden [(2,13),(1,288),(3,514)]),.base (.forbidden [(3,13),(0,288),(2,514)]),.base (.forbidden [(3,13),(1,288),(0,514)]),.base (.forbidden [(3,13),(1,288),(2,514)]),.base (.forbidden [(0,13),(1,288),(3,528)]),.base (.forbidden [(0,13),(2,288),(3,528)]),.base (.forbidden [(0,13),(3,288),(2,528)])]
private theorem ok1800 : sourceBatch canon pool i pins db 1800 t1800=true := by decide +kernel
theorem src1808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1808 := sourceExtend h (src1800 h) ok1800
private def t1808 : Array Src := #[.base (.forbidden [(1,13),(0,288),(2,528)]),.base (.forbidden [(1,13),(3,288),(2,528)]),.base (.forbidden [(2,13),(0,288),(1,528)]),.base (.forbidden [(3,13),(0,288),(1,528)]),.base (.forbidden [(3,13),(0,288),(2,528)]),.base (.forbidden [(3,13),(1,288),(0,528)]),.base (.forbidden [(3,13),(1,288),(2,528)]),.base (.forbidden [(3,13),(2,288),(1,528)])]
private theorem ok1808 : sourceBatch canon pool i pins db 1808 t1808=true := by decide +kernel
theorem src1816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1816 := sourceExtend h (src1808 h) ok1808
private def t1816 : Array Src := #[.base (.forbidden [(0,13),(1,288),(3,576)]),.base (.forbidden [(0,13),(2,288),(3,576)]),.base (.forbidden [(1,13),(0,288),(2,576)]),.base (.forbidden [(1,13),(2,288),(0,576)]),.base (.forbidden [(1,13),(2,288),(3,576)]),.base (.forbidden [(1,13),(3,288),(2,576)]),.base (.forbidden [(2,13),(0,288),(1,576)]),.base (.forbidden [(2,13),(0,288),(3,576)])]
private theorem ok1816 : sourceBatch canon pool i pins db 1816 t1816=true := by decide +kernel
theorem src1824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1824 := sourceExtend h (src1816 h) ok1816
private def t1824 : Array Src := #[.base (.forbidden [(2,13),(1,288),(3,576)]),.base (.forbidden [(2,13),(3,288),(0,576)]),.base (.forbidden [(2,13),(3,288),(1,576)]),.base (.forbidden [(3,13),(0,288),(2,576)]),.base (.forbidden [(3,13),(1,288),(0,576)]),.base (.forbidden [(3,13),(1,288),(2,576)]),.base (.forbidden [(3,13),(2,288),(0,576)]),.base (.forbidden [(3,13),(2,288),(1,576)])]
private theorem ok1824 : sourceBatch canon pool i pins db 1824 t1824=true := by decide +kernel
theorem src1832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1832 := sourceExtend h (src1824 h) ok1824
private def t1832 : Array Src := #[.base (.forbidden [(0,13),(1,288),(3,640)]),.base (.forbidden [(0,13),(2,288),(3,640)]),.base (.forbidden [(1,13),(0,288),(3,640)]),.base (.forbidden [(1,13),(2,288),(3,640)]),.base (.forbidden [(2,13),(0,288),(3,640)]),.base (.forbidden [(2,13),(1,288),(3,640)]),.base (.forbidden [(0,13),(1,320),(3,514)]),.base (.forbidden [(0,13),(2,320),(3,514)])]
private theorem ok1832 : sourceBatch canon pool i pins db 1832 t1832=true := by decide +kernel
theorem src1840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1840 := sourceExtend h (src1832 h) ok1832
private def t1840 : Array Src := #[.base (.forbidden [(0,13),(3,320),(1,514)]),.base (.forbidden [(0,13),(3,320),(2,514)]),.base (.forbidden [(1,13),(0,320),(2,514)]),.base (.forbidden [(1,13),(2,320),(0,514)]),.base (.forbidden [(1,13),(3,320),(0,514)]),.base (.forbidden [(1,13),(3,320),(2,514)]),.base (.forbidden [(2,13),(0,320),(1,514)]),.base (.forbidden [(2,13),(1,320),(3,514)])]
private theorem ok1840 : sourceBatch canon pool i pins db 1840 t1840=true := by decide +kernel
theorem src1848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1848 := sourceExtend h (src1840 h) ok1840
private def t1848 : Array Src := #[.base (.forbidden [(2,13),(3,320),(0,514)]),.base (.forbidden [(2,13),(3,320),(1,514)]),.base (.forbidden [(3,13),(0,320),(2,514)]),.base (.forbidden [(3,13),(1,320),(2,514)]),.base (.forbidden [(3,13),(2,320),(1,514)]),.base (.forbidden [(0,13),(1,320),(3,528)]),.base (.forbidden [(0,13),(2,320),(3,528)]),.base (.forbidden [(0,13),(3,320),(1,528)])]
private theorem ok1848 : sourceBatch canon pool i pins db 1848 t1848=true := by decide +kernel
theorem src1856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1856 := sourceExtend h (src1848 h) ok1848
end FiveSorted
