import FiveSortedSrc92

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5952 : Array Src := #[.base (.forbidden [(0,72),(3,160),(2,513)]),.base (.forbidden [(1,72),(2,160),(0,513)]),.base (.forbidden [(1,72),(2,160),(3,513)]),.base (.forbidden [(1,72),(3,160),(2,513)]),.base (.forbidden [(2,72),(0,160),(1,513)]),.base (.forbidden [(2,72),(1,160),(0,513)]),.base (.forbidden [(2,72),(3,160),(0,513)]),.base (.forbidden [(2,72),(3,160),(1,513)])]
private theorem ok5952 : sourceBatch canon pool i pins db 5952 t5952=true := by decide +kernel
theorem src5960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5960 := sourceExtend h (src5952 h) ok5952
private def t5960 : Array Src := #[.base (.forbidden [(3,72),(0,160),(2,513)]),.base (.forbidden [(3,72),(1,160),(0,513)]),.base (.forbidden [(3,72),(1,160),(2,513)]),.base (.forbidden [(3,72),(2,160),(0,513)]),.base (.forbidden [(3,72),(2,160),(1,513)]),.base (.forbidden [(0,72),(1,160),(2,768)]),.base (.forbidden [(0,72),(1,160),(3,768)]),.base (.forbidden [(0,72),(2,160),(1,768)])]
private theorem ok5960 : sourceBatch canon pool i pins db 5960 t5960=true := by decide +kernel
theorem src5968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5968 := sourceExtend h (src5960 h) ok5960
private def t5968 : Array Src := #[.base (.forbidden [(0,72),(2,160),(3,768)]),.base (.forbidden [(0,72),(3,160),(1,768)]),.base (.forbidden [(0,72),(3,160),(2,768)]),.base (.forbidden [(1,72),(2,160),(0,768)]),.base (.forbidden [(1,72),(2,160),(3,768)]),.base (.forbidden [(1,72),(3,160),(0,768)]),.base (.forbidden [(2,72),(0,160),(1,768)]),.base (.forbidden [(2,72),(1,160),(0,768)])]
private theorem ok5968 : sourceBatch canon pool i pins db 5968 t5968=true := by decide +kernel
theorem src5976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5976 := sourceExtend h (src5968 h) ok5968
private def t5976 : Array Src := #[.base (.forbidden [(2,72),(3,160),(0,768)]),.base (.forbidden [(2,72),(3,160),(1,768)]),.base (.forbidden [(3,72),(0,160),(1,768)]),.base (.forbidden [(3,72),(1,160),(0,768)]),.base (.forbidden [(3,72),(1,160),(2,768)]),.base (.forbidden [(3,72),(2,160),(0,768)]),.base (.forbidden [(3,72),(2,160),(1,768)]),.base (.forbidden [(0,72),(1,257),(2,544)])]
private theorem ok5976 : sourceBatch canon pool i pins db 5976 t5976=true := by decide +kernel
theorem src5984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5984 := sourceExtend h (src5976 h) ok5976
private def t5984 : Array Src := #[.base (.forbidden [(0,72),(1,257),(3,544)]),.base (.forbidden [(0,72),(2,257),(1,544)]),.base (.forbidden [(0,72),(2,257),(3,544)]),.base (.forbidden [(0,72),(3,257),(1,544)]),.base (.forbidden [(0,72),(3,257),(2,544)]),.base (.forbidden [(1,72),(0,257),(2,544)]),.base (.forbidden [(1,72),(0,257),(3,544)]),.base (.forbidden [(1,72),(2,257),(0,544)])]
private theorem ok5984 : sourceBatch canon pool i pins db 5984 t5984=true := by decide +kernel
theorem src5992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5992 := sourceExtend h (src5984 h) ok5984
private def t5992 : Array Src := #[.base (.forbidden [(1,72),(2,257),(3,544)]),.base (.forbidden [(1,72),(3,257),(0,544)]),.base (.forbidden [(1,72),(3,257),(2,544)]),.base (.forbidden [(2,72),(0,257),(3,544)]),.base (.forbidden [(2,72),(1,257),(0,544)]),.base (.forbidden [(2,72),(1,257),(3,544)]),.base (.forbidden [(2,72),(3,257),(0,544)]),.base (.forbidden [(2,72),(3,257),(1,544)])]
private theorem ok5992 : sourceBatch canon pool i pins db 5992 t5992=true := by decide +kernel
theorem src6000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6000 := sourceExtend h (src5992 h) ok5992
private def t6000 : Array Src := #[.base (.forbidden [(3,72),(0,257),(1,544)]),.base (.forbidden [(3,72),(0,257),(2,544)]),.base (.forbidden [(3,72),(1,257),(0,544)]),.base (.forbidden [(3,72),(1,257),(2,544)]),.base (.forbidden [(3,72),(2,257),(0,544)]),.base (.forbidden [(3,72),(2,257),(1,544)]),.base (.forbidden [(0,72),(1,257),(3,640)]),.base (.forbidden [(0,72),(2,257),(3,640)])]
private theorem ok6000 : sourceBatch canon pool i pins db 6000 t6000=true := by decide +kernel
theorem src6008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6008 := sourceExtend h (src6000 h) ok6000
private def t6008 : Array Src := #[.base (.forbidden [(1,72),(0,257),(3,640)]),.base (.forbidden [(1,72),(2,257),(3,640)]),.base (.forbidden [(2,72),(0,257),(3,640)]),.base (.forbidden [(2,72),(1,257),(3,640)]),.base (.forbidden [(0,72),(1,258),(2,516)]),.base (.forbidden [(0,72),(1,258),(3,516)]),.base (.forbidden [(0,72),(2,258),(1,516)]),.base (.forbidden [(0,72),(2,258),(3,516)])]
private theorem ok6008 : sourceBatch canon pool i pins db 6008 t6008=true := by decide +kernel
theorem src6016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6016 := sourceExtend h (src6008 h) ok6008
end FiveSorted
