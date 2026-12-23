import FiveSortedSrc28

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1856 : Array Src := #[.base (.forbidden [(0,13),(3,320),(2,528)]),.base (.forbidden [(1,13),(0,320),(2,528)]),.base (.forbidden [(1,13),(2,320),(0,528)]),.base (.forbidden [(1,13),(3,320),(0,528)]),.base (.forbidden [(1,13),(3,320),(2,528)]),.base (.forbidden [(2,13),(0,320),(1,528)]),.base (.forbidden [(2,13),(0,320),(3,528)]),.base (.forbidden [(2,13),(3,320),(0,528)])]
private theorem ok1856 : sourceBatch canon pool i pins db 1856 t1856=true := by decide +kernel
theorem src1864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1864 := sourceExtend h (src1856 h) ok1856
private def t1864 : Array Src := #[.base (.forbidden [(2,13),(3,320),(1,528)]),.base (.forbidden [(3,13),(0,320),(1,528)]),.base (.forbidden [(3,13),(0,320),(2,528)]),.base (.forbidden [(3,13),(1,320),(0,528)]),.base (.forbidden [(3,13),(1,320),(2,528)]),.base (.forbidden [(3,13),(2,320),(0,528)]),.base (.forbidden [(0,13),(1,320),(3,544)]),.base (.forbidden [(0,13),(2,320),(3,544)])]
private theorem ok1864 : sourceBatch canon pool i pins db 1864 t1864=true := by decide +kernel
theorem src1872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1872 := sourceExtend h (src1864 h) ok1864
private def t1872 : Array Src := #[.base (.forbidden [(0,13),(3,320),(1,544)]),.base (.forbidden [(0,13),(3,320),(2,544)]),.base (.forbidden [(1,13),(0,320),(2,544)]),.base (.forbidden [(1,13),(0,320),(3,544)]),.base (.forbidden [(1,13),(3,320),(2,544)]),.base (.forbidden [(2,13),(0,320),(3,544)]),.base (.forbidden [(2,13),(1,320),(0,544)]),.base (.forbidden [(2,13),(1,320),(3,544)])]
private theorem ok1872 : sourceBatch canon pool i pins db 1872 t1872=true := by decide +kernel
theorem src1880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1880 := sourceExtend h (src1872 h) ok1872
private def t1880 : Array Src := #[.base (.forbidden [(2,13),(3,320),(0,544)]),.base (.forbidden [(2,13),(3,320),(1,544)]),.base (.forbidden [(3,13),(0,320),(2,544)]),.base (.forbidden [(3,13),(1,320),(2,544)]),.base (.forbidden [(3,13),(2,320),(0,544)]),.base (.forbidden [(0,13),(1,320),(3,640)]),.base (.forbidden [(0,13),(2,320),(3,640)]),.base (.forbidden [(1,13),(0,320),(3,640)])]
private theorem ok1880 : sourceBatch canon pool i pins db 1880 t1880=true := by decide +kernel
theorem src1888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1888 := sourceExtend h (src1880 h) ok1880
private def t1888 : Array Src := #[.base (.forbidden [(1,13),(2,320),(3,640)]),.base (.forbidden [(2,13),(0,320),(3,640)]),.base (.forbidden [(2,13),(1,320),(3,640)]),.base (.forbidden [(0,13),(2,384),(1,514)]),.base (.forbidden [(0,13),(2,384),(3,514)]),.base (.forbidden [(0,13),(3,384),(1,514)]),.base (.forbidden [(0,13),(3,384),(2,514)]),.base (.forbidden [(1,13),(2,384),(0,514)])]
private theorem ok1888 : sourceBatch canon pool i pins db 1888 t1888=true := by decide +kernel
theorem src1896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1896 := sourceExtend h (src1888 h) ok1888
private def t1896 : Array Src := #[.base (.forbidden [(1,13),(3,384),(0,514)]),.base (.forbidden [(1,13),(3,384),(2,514)]),.base (.forbidden [(2,13),(3,384),(0,514)]),.base (.forbidden [(2,13),(3,384),(1,514)]),.base (.forbidden [(3,13),(2,384),(0,514)]),.base (.forbidden [(3,13),(2,384),(1,514)]),.base (.forbidden [(0,13),(2,384),(1,528)]),.base (.forbidden [(0,13),(2,384),(3,528)])]
private theorem ok1896 : sourceBatch canon pool i pins db 1896 t1896=true := by decide +kernel
theorem src1904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1904 := sourceExtend h (src1896 h) ok1896
private def t1904 : Array Src := #[.base (.forbidden [(0,13),(3,384),(1,528)]),.base (.forbidden [(0,13),(3,384),(2,528)]),.base (.forbidden [(1,13),(2,384),(0,528)]),.base (.forbidden [(1,13),(3,384),(0,528)]),.base (.forbidden [(1,13),(3,384),(2,528)]),.base (.forbidden [(2,13),(3,384),(0,528)]),.base (.forbidden [(2,13),(3,384),(1,528)]),.base (.forbidden [(3,13),(2,384),(0,528)])]
private theorem ok1904 : sourceBatch canon pool i pins db 1904 t1904=true := by decide +kernel
theorem src1912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1912 := sourceExtend h (src1904 h) ok1904
private def t1912 : Array Src := #[.base (.forbidden [(3,13),(2,384),(1,528)]),.base (.forbidden [(0,13),(2,384),(1,544)]),.base (.forbidden [(0,13),(2,384),(3,544)]),.base (.forbidden [(0,13),(3,384),(1,544)]),.base (.forbidden [(0,13),(3,384),(2,544)]),.base (.forbidden [(1,13),(2,384),(0,544)]),.base (.forbidden [(1,13),(3,384),(0,544)]),.base (.forbidden [(1,13),(3,384),(2,544)])]
private theorem ok1912 : sourceBatch canon pool i pins db 1912 t1912=true := by decide +kernel
theorem src1920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1920 := sourceExtend h (src1912 h) ok1912
end FiveSorted
