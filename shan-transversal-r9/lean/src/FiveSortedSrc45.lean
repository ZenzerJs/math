import FiveSortedSrc44

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2880 : Array Src := #[.base (.forbidden [(0,24),(3,160),(1,768)]),.base (.forbidden [(1,24),(2,160),(0,768)]),.base (.forbidden [(1,24),(2,160),(3,768)]),.base (.forbidden [(1,24),(3,160),(0,768)]),.base (.forbidden [(1,24),(3,160),(2,768)]),.base (.forbidden [(2,24),(0,160),(1,768)]),.base (.forbidden [(2,24),(1,160),(0,768)]),.base (.forbidden [(2,24),(3,160),(1,768)])]
private theorem ok2880 : sourceBatch canon pool i pins db 2880 t2880=true := by decide +kernel
theorem src2888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2888 := sourceExtend h (src2880 h) ok2880
private def t2888 : Array Src := #[.base (.forbidden [(3,24),(0,160),(1,768)]),.base (.forbidden [(3,24),(1,160),(0,768)]),.base (.forbidden [(3,24),(1,160),(2,768)]),.base (.forbidden [(3,24),(2,160),(0,768)]),.base (.forbidden [(3,24),(2,160),(1,768)]),.base (.forbidden [(0,24),(1,260),(2,544)]),.base (.forbidden [(0,24),(1,260),(3,544)]),.base (.forbidden [(0,24),(2,260),(1,544)])]
private theorem ok2888 : sourceBatch canon pool i pins db 2888 t2888=true := by decide +kernel
theorem src2896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2896 := sourceExtend h (src2888 h) ok2888
private def t2896 : Array Src := #[.base (.forbidden [(0,24),(2,260),(3,544)]),.base (.forbidden [(0,24),(3,260),(1,544)]),.base (.forbidden [(0,24),(3,260),(2,544)]),.base (.forbidden [(1,24),(0,260),(2,544)]),.base (.forbidden [(1,24),(0,260),(3,544)]),.base (.forbidden [(1,24),(2,260),(0,544)]),.base (.forbidden [(1,24),(2,260),(3,544)]),.base (.forbidden [(1,24),(3,260),(0,544)])]
private theorem ok2896 : sourceBatch canon pool i pins db 2896 t2896=true := by decide +kernel
theorem src2904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2904 := sourceExtend h (src2896 h) ok2896
private def t2904 : Array Src := #[.base (.forbidden [(1,24),(3,260),(2,544)]),.base (.forbidden [(2,24),(0,260),(1,544)]),.base (.forbidden [(2,24),(0,260),(3,544)]),.base (.forbidden [(2,24),(1,260),(0,544)]),.base (.forbidden [(2,24),(1,260),(3,544)]),.base (.forbidden [(2,24),(3,260),(0,544)]),.base (.forbidden [(2,24),(3,260),(1,544)]),.base (.forbidden [(3,24),(0,260),(1,544)])]
private theorem ok2904 : sourceBatch canon pool i pins db 2904 t2904=true := by decide +kernel
theorem src2912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2912 := sourceExtend h (src2904 h) ok2904
private def t2912 : Array Src := #[.base (.forbidden [(3,24),(0,260),(2,544)]),.base (.forbidden [(3,24),(1,260),(0,544)]),.base (.forbidden [(3,24),(1,260),(2,544)]),.base (.forbidden [(3,24),(2,260),(0,544)]),.base (.forbidden [(3,24),(2,260),(1,544)]),.base (.forbidden [(0,24),(1,260),(3,640)]),.base (.forbidden [(0,24),(2,260),(3,640)]),.base (.forbidden [(1,24),(0,260),(3,640)])]
private theorem ok2912 : sourceBatch canon pool i pins db 2912 t2912=true := by decide +kernel
theorem src2920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2920 := sourceExtend h (src2912 h) ok2912
private def t2920 : Array Src := #[.base (.forbidden [(1,24),(2,260),(3,640)]),.base (.forbidden [(2,24),(0,260),(3,640)]),.base (.forbidden [(2,24),(1,260),(3,640)]),.base (.forbidden [(0,24),(1,288),(2,516)]),.base (.forbidden [(0,24),(1,288),(3,516)]),.base (.forbidden [(0,24),(2,288),(1,516)]),.base (.forbidden [(0,24),(2,288),(3,516)]),.base (.forbidden [(0,24),(3,288),(1,516)])]
private theorem ok2920 : sourceBatch canon pool i pins db 2920 t2920=true := by decide +kernel
theorem src2928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2928 := sourceExtend h (src2920 h) ok2920
private def t2928 : Array Src := #[.base (.forbidden [(0,24),(3,288),(2,516)]),.base (.forbidden [(1,24),(0,288),(2,516)]),.base (.forbidden [(1,24),(0,288),(3,516)]),.base (.forbidden [(1,24),(2,288),(0,516)]),.base (.forbidden [(1,24),(2,288),(3,516)]),.base (.forbidden [(1,24),(3,288),(0,516)]),.base (.forbidden [(1,24),(3,288),(2,516)]),.base (.forbidden [(2,24),(0,288),(1,516)])]
private theorem ok2928 : sourceBatch canon pool i pins db 2928 t2928=true := by decide +kernel
theorem src2936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2936 := sourceExtend h (src2928 h) ok2928
private def t2936 : Array Src := #[.base (.forbidden [(2,24),(0,288),(3,516)]),.base (.forbidden [(2,24),(1,288),(0,516)]),.base (.forbidden [(2,24),(1,288),(3,516)]),.base (.forbidden [(2,24),(3,288),(0,516)]),.base (.forbidden [(2,24),(3,288),(1,516)]),.base (.forbidden [(3,24),(0,288),(1,516)]),.base (.forbidden [(3,24),(0,288),(2,516)]),.base (.forbidden [(3,24),(1,288),(0,516)])]
private theorem ok2936 : sourceBatch canon pool i pins db 2936 t2936=true := by decide +kernel
theorem src2944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2944 := sourceExtend h (src2936 h) ok2936
end FiveSorted
