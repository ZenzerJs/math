import FiveSortedSrc45

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2944 : Array Src := #[.base (.forbidden [(3,24),(1,288),(2,516)]),.base (.forbidden [(3,24),(2,288),(0,516)]),.base (.forbidden [(3,24),(2,288),(1,516)]),.base (.forbidden [(0,24),(1,288),(3,640)]),.base (.forbidden [(0,24),(2,288),(3,640)]),.base (.forbidden [(1,24),(0,288),(3,640)]),.base (.forbidden [(1,24),(2,288),(3,640)]),.base (.forbidden [(2,24),(0,288),(3,640)])]
private theorem ok2944 : sourceBatch canon pool i pins db 2944 t2944=true := by decide +kernel
theorem src2952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2952 := sourceExtend h (src2944 h) ok2944
private def t2952 : Array Src := #[.base (.forbidden [(2,24),(1,288),(3,640)]),.base (.forbidden [(3,24),(2,288),(1,640)]),.base (.forbidden [(0,24),(2,384),(1,516)]),.base (.forbidden [(0,24),(3,384),(1,516)]),.base (.forbidden [(0,24),(3,384),(2,516)]),.base (.forbidden [(1,24),(2,384),(0,516)]),.base (.forbidden [(1,24),(2,384),(3,516)]),.base (.forbidden [(1,24),(3,384),(0,516)])]
private theorem ok2952 : sourceBatch canon pool i pins db 2952 t2952=true := by decide +kernel
theorem src2960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2960 := sourceExtend h (src2952 h) ok2952
private def t2960 : Array Src := #[.base (.forbidden [(1,24),(3,384),(2,516)]),.base (.forbidden [(2,24),(3,384),(0,516)]),.base (.forbidden [(2,24),(3,384),(1,516)]),.base (.forbidden [(3,24),(2,384),(0,516)]),.base (.forbidden [(3,24),(2,384),(1,516)]),.base (.forbidden [(0,24),(2,384),(1,544)]),.base (.forbidden [(0,24),(3,384),(1,544)]),.base (.forbidden [(0,24),(3,384),(2,544)])]
private theorem ok2960 : sourceBatch canon pool i pins db 2960 t2960=true := by decide +kernel
theorem src2968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2968 := sourceExtend h (src2960 h) ok2960
private def t2968 : Array Src := #[.base (.forbidden [(1,24),(2,384),(0,544)]),.base (.forbidden [(1,24),(3,384),(0,544)]),.base (.forbidden [(1,24),(3,384),(2,544)]),.base (.forbidden [(2,24),(3,384),(0,544)]),.base (.forbidden [(2,24),(3,384),(1,544)]),.base (.forbidden [(3,24),(2,384),(0,544)]),.base (.forbidden [(3,24),(2,384),(1,544)]),.base (.forbidden [(0,36),(1,67),(2,136)])]
private theorem ok2968 : sourceBatch canon pool i pins db 2968 t2968=true := by decide +kernel
theorem src2976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2976 := sourceExtend h (src2968 h) ok2968
private def t2976 : Array Src := #[.base (.forbidden [(0,36),(2,67),(1,136)]),.base (.forbidden [(0,36),(3,67),(1,136)]),.base (.forbidden [(0,36),(3,67),(2,136)]),.base (.forbidden [(1,36),(2,67),(0,136)]),.base (.forbidden [(1,36),(3,67),(0,136)]),.base (.forbidden [(1,36),(3,67),(2,136)]),.base (.forbidden [(2,36),(0,67),(1,136)]),.base (.forbidden [(2,36),(1,67),(0,136)])]
private theorem ok2976 : sourceBatch canon pool i pins db 2976 t2976=true := by decide +kernel
theorem src2984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2984 := sourceExtend h (src2976 h) ok2976
private def t2984 : Array Src := #[.base (.forbidden [(2,36),(3,67),(0,136)]),.base (.forbidden [(2,36),(3,67),(1,136)]),.base (.forbidden [(3,36),(1,67),(0,136)]),.base (.forbidden [(3,36),(1,67),(2,136)]),.base (.forbidden [(3,36),(2,67),(1,136)]),.base (.forbidden [(0,36),(1,67),(2,144)]),.base (.forbidden [(0,36),(2,67),(1,144)]),.base (.forbidden [(0,36),(3,67),(1,144)])]
private theorem ok2984 : sourceBatch canon pool i pins db 2984 t2984=true := by decide +kernel
theorem src2992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2992 := sourceExtend h (src2984 h) ok2984
private def t2992 : Array Src := #[.base (.forbidden [(0,36),(3,67),(2,144)]),.base (.forbidden [(1,36),(0,67),(2,144)]),.base (.forbidden [(1,36),(2,67),(0,144)]),.base (.forbidden [(1,36),(3,67),(2,144)]),.base (.forbidden [(2,36),(0,67),(1,144)]),.base (.forbidden [(2,36),(3,67),(1,144)]),.base (.forbidden [(3,36),(0,67),(1,144)]),.base (.forbidden [(3,36),(1,67),(0,144)])]
private theorem ok2992 : sourceBatch canon pool i pins db 2992 t2992=true := by decide +kernel
theorem src3000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3000 := sourceExtend h (src2992 h) ok2992
private def t3000 : Array Src := #[.base (.forbidden [(3,36),(1,67),(2,144)]),.base (.forbidden [(3,36),(2,67),(1,144)]),.base (.forbidden [(0,36),(1,67),(2,264)]),.base (.forbidden [(0,36),(2,67),(1,264)]),.base (.forbidden [(0,36),(3,67),(2,264)]),.base (.forbidden [(1,36),(2,67),(0,264)]),.base (.forbidden [(1,36),(3,67),(0,264)]),.base (.forbidden [(1,36),(3,67),(2,264)])]
private theorem ok3000 : sourceBatch canon pool i pins db 3000 t3000=true := by decide +kernel
theorem src3008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3008 := sourceExtend h (src3000 h) ok3000
end FiveSorted
