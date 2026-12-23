import FiveSortedSrc91

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5888 : Array Src := #[.base (.forbidden [(3,72),(1,132),(0,258)]),.base (.forbidden [(3,72),(1,132),(2,258)]),.base (.forbidden [(3,72),(2,132),(0,258)]),.base (.forbidden [(0,72),(1,132),(2,514)]),.base (.forbidden [(0,72),(1,132),(3,514)]),.base (.forbidden [(0,72),(2,132),(3,514)]),.base (.forbidden [(1,72),(0,132),(2,514)]),.base (.forbidden [(1,72),(0,132),(3,514)])]
private theorem ok5888 : sourceBatch canon pool i pins db 5888 t5888=true := by decide +kernel
theorem src5896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5896 := sourceExtend h (src5888 h) ok5888
private def t5896 : Array Src := #[.base (.forbidden [(1,72),(2,132),(0,514)]),.base (.forbidden [(1,72),(2,132),(3,514)]),.base (.forbidden [(2,72),(0,132),(1,514)]),.base (.forbidden [(2,72),(0,132),(3,514)]),.base (.forbidden [(2,72),(1,132),(0,514)]),.base (.forbidden [(2,72),(1,132),(3,514)]),.base (.forbidden [(3,72),(0,132),(1,514)]),.base (.forbidden [(3,72),(0,132),(2,514)])]
private theorem ok5896 : sourceBatch canon pool i pins db 5896 t5896=true := by decide +kernel
theorem src5904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5904 := sourceExtend h (src5896 h) ok5896
private def t5904 : Array Src := #[.base (.forbidden [(3,72),(1,132),(0,514)]),.base (.forbidden [(3,72),(1,132),(2,514)]),.base (.forbidden [(3,72),(2,132),(0,514)]),.base (.forbidden [(0,72),(1,132),(2,768)]),.base (.forbidden [(0,72),(1,132),(3,768)]),.base (.forbidden [(0,72),(2,132),(1,768)]),.base (.forbidden [(0,72),(2,132),(3,768)]),.base (.forbidden [(0,72),(3,132),(1,768)])]
private theorem ok5904 : sourceBatch canon pool i pins db 5904 t5904=true := by decide +kernel
theorem src5912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5912 := sourceExtend h (src5904 h) ok5904
private def t5912 : Array Src := #[.base (.forbidden [(1,72),(0,132),(2,768)]),.base (.forbidden [(1,72),(0,132),(3,768)]),.base (.forbidden [(1,72),(2,132),(0,768)]),.base (.forbidden [(1,72),(2,132),(3,768)]),.base (.forbidden [(1,72),(3,132),(0,768)]),.base (.forbidden [(2,72),(0,132),(1,768)]),.base (.forbidden [(2,72),(0,132),(3,768)]),.base (.forbidden [(2,72),(1,132),(0,768)])]
private theorem ok5912 : sourceBatch canon pool i pins db 5912 t5912=true := by decide +kernel
theorem src5920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5920 := sourceExtend h (src5912 h) ok5912
private def t5920 : Array Src := #[.base (.forbidden [(2,72),(1,132),(3,768)]),.base (.forbidden [(3,72),(0,132),(1,768)]),.base (.forbidden [(3,72),(0,132),(2,768)]),.base (.forbidden [(3,72),(1,132),(0,768)]),.base (.forbidden [(3,72),(1,132),(2,768)]),.base (.forbidden [(3,72),(2,132),(0,768)]),.base (.forbidden [(3,72),(2,132),(1,768)]),.base (.forbidden [(0,72),(1,160),(2,257)])]
private theorem ok5920 : sourceBatch canon pool i pins db 5920 t5920=true := by decide +kernel
theorem src5928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5928 := sourceExtend h (src5920 h) ok5920
private def t5928 : Array Src := #[.base (.forbidden [(0,72),(1,160),(3,257)]),.base (.forbidden [(0,72),(2,160),(1,257)]),.base (.forbidden [(0,72),(2,160),(3,257)]),.base (.forbidden [(0,72),(3,160),(1,257)]),.base (.forbidden [(0,72),(3,160),(2,257)]),.base (.forbidden [(1,72),(2,160),(0,257)]),.base (.forbidden [(1,72),(2,160),(3,257)]),.base (.forbidden [(1,72),(3,160),(0,257)])]
private theorem ok5928 : sourceBatch canon pool i pins db 5928 t5928=true := by decide +kernel
theorem src5936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5936 := sourceExtend h (src5928 h) ok5928
private def t5936 : Array Src := #[.base (.forbidden [(1,72),(3,160),(2,257)]),.base (.forbidden [(2,72),(0,160),(3,257)]),.base (.forbidden [(2,72),(1,160),(0,257)]),.base (.forbidden [(2,72),(1,160),(3,257)]),.base (.forbidden [(2,72),(3,160),(0,257)]),.base (.forbidden [(2,72),(3,160),(1,257)]),.base (.forbidden [(3,72),(0,160),(1,257)]),.base (.forbidden [(3,72),(1,160),(0,257)])]
private theorem ok5936 : sourceBatch canon pool i pins db 5936 t5936=true := by decide +kernel
theorem src5944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5944 := sourceExtend h (src5936 h) ok5936
private def t5944 : Array Src := #[.base (.forbidden [(3,72),(1,160),(2,257)]),.base (.forbidden [(3,72),(2,160),(0,257)]),.base (.forbidden [(3,72),(2,160),(1,257)]),.base (.forbidden [(0,72),(1,160),(2,513)]),.base (.forbidden [(0,72),(1,160),(3,513)]),.base (.forbidden [(0,72),(2,160),(1,513)]),.base (.forbidden [(0,72),(2,160),(3,513)]),.base (.forbidden [(0,72),(3,160),(1,513)])]
private theorem ok5944 : sourceBatch canon pool i pins db 5944 t5944=true := by decide +kernel
theorem src5952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5952 := sourceExtend h (src5944 h) ok5944
end FiveSorted
