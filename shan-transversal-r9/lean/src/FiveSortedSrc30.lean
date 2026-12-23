import FiveSortedSrc29

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1920 : Array Src := #[.base (.forbidden [(2,13),(3,384),(0,544)]),.base (.forbidden [(2,13),(3,384),(1,544)]),.base (.forbidden [(3,13),(2,384),(0,544)]),.base (.forbidden [(3,13),(2,384),(1,544)]),.base (.forbidden [(0,13),(2,384),(1,576)]),.base (.forbidden [(0,13),(2,384),(3,576)]),.base (.forbidden [(0,13),(3,384),(1,576)]),.base (.forbidden [(0,13),(3,384),(2,576)])]
private theorem ok1920 : sourceBatch canon pool i pins db 1920 t1920=true := by decide +kernel
theorem src1928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1928 := sourceExtend h (src1920 h) ok1920
private def t1928 : Array Src := #[.base (.forbidden [(1,13),(2,384),(0,576)]),.base (.forbidden [(1,13),(3,384),(0,576)]),.base (.forbidden [(1,13),(3,384),(2,576)]),.base (.forbidden [(2,13),(3,384),(0,576)]),.base (.forbidden [(2,13),(3,384),(1,576)]),.base (.forbidden [(3,13),(2,384),(0,576)]),.base (.forbidden [(3,13),(2,384),(1,576)]),.base (.forbidden [(1,22),(2,72),(0,129)])]
private theorem ok1928 : sourceBatch canon pool i pins db 1928 t1928=true := by decide +kernel
theorem src1936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1936 := sourceExtend h (src1928 h) ok1928
private def t1936 : Array Src := #[.base (.forbidden [(1,22),(3,72),(0,129)]),.base (.forbidden [(2,22),(1,72),(0,129)]),.base (.forbidden [(2,22),(3,72),(0,129)]),.base (.forbidden [(3,22),(1,72),(0,129)]),.base (.forbidden [(3,22),(2,72),(0,129)]),.base (.forbidden [(0,22),(1,72),(2,160)]),.base (.forbidden [(0,22),(2,72),(1,160)]),.base (.forbidden [(0,22),(3,72),(1,160)])]
private theorem ok1936 : sourceBatch canon pool i pins db 1936 t1936=true := by decide +kernel
theorem src1944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1944 := sourceExtend h (src1936 h) ok1936
private def t1944 : Array Src := #[.base (.forbidden [(0,22),(3,72),(2,160)]),.base (.forbidden [(1,22),(0,72),(2,160)]),.base (.forbidden [(1,22),(3,72),(0,160)]),.base (.forbidden [(1,22),(3,72),(2,160)]),.base (.forbidden [(2,22),(3,72),(0,160)]),.base (.forbidden [(2,22),(3,72),(1,160)]),.base (.forbidden [(3,22),(0,72),(1,160)]),.base (.forbidden [(3,22),(0,72),(2,160)])]
private theorem ok1944 : sourceBatch canon pool i pins db 1944 t1944=true := by decide +kernel
theorem src1952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1952 := sourceExtend h (src1944 h) ok1944
private def t1952 : Array Src := #[.base (.forbidden [(3,22),(1,72),(2,160)]),.base (.forbidden [(3,22),(2,72),(1,160)]),.base (.forbidden [(0,22),(2,72),(3,257)]),.base (.forbidden [(0,22),(3,72),(1,257)]),.base (.forbidden [(2,22),(1,72),(3,257)]),.base (.forbidden [(2,22),(3,72),(0,257)]),.base (.forbidden [(2,22),(3,72),(1,257)]),.base (.forbidden [(3,22),(0,72),(1,257)])]
private theorem ok1952 : sourceBatch canon pool i pins db 1952 t1952=true := by decide +kernel
theorem src1960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1960 := sourceExtend h (src1952 h) ok1952
private def t1960 : Array Src := #[.base (.forbidden [(3,22),(0,72),(2,257)]),.base (.forbidden [(1,22),(0,72),(2,288)]),.base (.forbidden [(1,22),(2,72),(3,288)]),.base (.forbidden [(2,22),(1,72),(0,288)]),.base (.forbidden [(2,22),(3,72),(0,288)]),.base (.forbidden [(3,22),(0,72),(1,288)]),.base (.forbidden [(3,22),(1,72),(2,288)]),.base (.forbidden [(3,22),(2,72),(0,288)])]
private theorem ok1960 : sourceBatch canon pool i pins db 1960 t1960=true := by decide +kernel
theorem src1968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1968 := sourceExtend h (src1960 h) ok1960
private def t1968 : Array Src := #[.base (.forbidden [(0,22),(1,72),(2,384)]),.base (.forbidden [(0,22),(1,72),(3,384)]),.base (.forbidden [(0,22),(2,72),(3,384)]),.base (.forbidden [(0,22),(3,72),(2,384)]),.base (.forbidden [(1,22),(0,72),(2,384)]),.base (.forbidden [(1,22),(0,72),(3,384)]),.base (.forbidden [(1,22),(2,72),(3,384)]),.base (.forbidden [(1,22),(3,72),(2,384)])]
private theorem ok1968 : sourceBatch canon pool i pins db 1968 t1968=true := by decide +kernel
theorem src1976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1976 := sourceExtend h (src1968 h) ok1968
private def t1976 : Array Src := #[.base (.forbidden [(2,22),(0,72),(3,384)]),.base (.forbidden [(2,22),(1,72),(3,384)]),.base (.forbidden [(3,22),(0,72),(2,384)]),.base (.forbidden [(3,22),(1,72),(2,384)]),.base (.forbidden [(1,22),(3,72),(0,513)]),.base (.forbidden [(1,22),(3,72),(2,513)]),.base (.forbidden [(2,22),(0,72),(1,513)]),.base (.forbidden [(2,22),(0,72),(3,513)])]
private theorem ok1976 : sourceBatch canon pool i pins db 1976 t1976=true := by decide +kernel
theorem src1984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1984 := sourceExtend h (src1976 h) ok1976
end FiveSorted
