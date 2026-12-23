import FiveSortedSrc61

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3968 : Array Src := #[.base (.forbidden [(0,42),(3,384),(1,576)]),.base (.forbidden [(0,42),(3,384),(2,576)]),.base (.forbidden [(1,42),(2,384),(0,576)]),.base (.forbidden [(1,42),(3,384),(0,576)]),.base (.forbidden [(1,42),(3,384),(2,576)]),.base (.forbidden [(2,42),(3,384),(0,576)]),.base (.forbidden [(2,42),(3,384),(1,576)]),.base (.forbidden [(3,42),(2,384),(0,576)])]
private theorem ok3968 : sourceBatch canon pool i pins db 3968 t3968=true := by decide +kernel
theorem src3976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3976 := sourceExtend h (src3968 h) ok3968
private def t3976 : Array Src := #[.base (.forbidden [(3,42),(2,384),(1,576)]),.base (.forbidden [(1,49),(2,68),(0,130)]),.base (.forbidden [(1,49),(3,68),(0,130)]),.base (.forbidden [(2,49),(0,68),(1,130)]),.base (.forbidden [(2,49),(3,68),(0,130)]),.base (.forbidden [(2,49),(3,68),(1,130)]),.base (.forbidden [(3,49),(0,68),(1,130)]),.base (.forbidden [(3,49),(1,68),(0,130)])]
private theorem ok3976 : sourceBatch canon pool i pins db 3976 t3976=true := by decide +kernel
theorem src3984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3984 := sourceExtend h (src3976 h) ok3976
private def t3984 : Array Src := #[.base (.forbidden [(3,49),(2,68),(0,130)]),.base (.forbidden [(3,49),(2,68),(1,130)]),.base (.forbidden [(0,49),(2,68),(1,136)]),.base (.forbidden [(0,49),(3,68),(1,136)]),.base (.forbidden [(0,49),(3,68),(2,136)]),.base (.forbidden [(1,49),(0,68),(2,136)]),.base (.forbidden [(1,49),(0,68),(3,136)]),.base (.forbidden [(1,49),(2,68),(0,136)])]
private theorem ok3984 : sourceBatch canon pool i pins db 3984 t3984=true := by decide +kernel
theorem src3992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3992 := sourceExtend h (src3984 h) ok3984
private def t3992 : Array Src := #[.base (.forbidden [(1,49),(3,68),(0,136)]),.base (.forbidden [(1,49),(3,68),(2,136)]),.base (.forbidden [(2,49),(0,68),(1,136)]),.base (.forbidden [(2,49),(3,68),(0,136)]),.base (.forbidden [(2,49),(3,68),(1,136)]),.base (.forbidden [(3,49),(0,68),(1,136)]),.base (.forbidden [(3,49),(0,68),(2,136)]),.base (.forbidden [(3,49),(1,68),(0,136)])]
private theorem ok3992 : sourceBatch canon pool i pins db 3992 t3992=true := by decide +kernel
theorem src4000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4000 := sourceExtend h (src3992 h) ok3992
private def t4000 : Array Src := #[.base (.forbidden [(3,49),(1,68),(2,136)]),.base (.forbidden [(3,49),(2,68),(0,136)]),.base (.forbidden [(3,49),(2,68),(1,136)]),.base (.forbidden [(1,49),(0,68),(2,258)]),.base (.forbidden [(1,49),(3,68),(2,258)]),.base (.forbidden [(2,49),(1,68),(0,258)]),.base (.forbidden [(2,49),(1,68),(3,258)]),.base (.forbidden [(3,49),(0,68),(1,258)])]
private theorem ok4000 : sourceBatch canon pool i pins db 4000 t4000=true := by decide +kernel
theorem src4008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4008 := sourceExtend h (src4000 h) ok4000
private def t4008 : Array Src := #[.base (.forbidden [(3,49),(0,68),(2,258)]),.base (.forbidden [(3,49),(1,68),(0,258)]),.base (.forbidden [(3,49),(1,68),(2,258)]),.base (.forbidden [(3,49),(2,68),(0,258)]),.base (.forbidden [(0,49),(1,68),(2,264)]),.base (.forbidden [(0,49),(3,68),(2,264)]),.base (.forbidden [(1,49),(3,68),(0,264)]),.base (.forbidden [(1,49),(3,68),(2,264)])]
private theorem ok4008 : sourceBatch canon pool i pins db 4008 t4008=true := by decide +kernel
theorem src4016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4016 := sourceExtend h (src4008 h) ok4008
private def t4016 : Array Src := #[.base (.forbidden [(2,49),(0,68),(1,264)]),.base (.forbidden [(2,49),(3,68),(1,264)]),.base (.forbidden [(3,49),(0,68),(1,264)]),.base (.forbidden [(3,49),(0,68),(2,264)]),.base (.forbidden [(3,49),(1,68),(0,264)]),.base (.forbidden [(3,49),(1,68),(2,264)]),.base (.forbidden [(3,49),(2,68),(1,264)]),.base (.forbidden [(0,49),(1,68),(2,384)])]
private theorem ok4016 : sourceBatch canon pool i pins db 4016 t4016=true := by decide +kernel
theorem src4024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4024 := sourceExtend h (src4016 h) ok4016
private def t4024 : Array Src := #[.base (.forbidden [(0,49),(1,68),(3,384)]),.base (.forbidden [(0,49),(2,68),(3,384)]),.base (.forbidden [(0,49),(3,68),(2,384)]),.base (.forbidden [(1,49),(0,68),(2,384)]),.base (.forbidden [(1,49),(0,68),(3,384)]),.base (.forbidden [(1,49),(2,68),(3,384)]),.base (.forbidden [(1,49),(3,68),(2,384)]),.base (.forbidden [(2,49),(0,68),(3,384)])]
private theorem ok4024 : sourceBatch canon pool i pins db 4024 t4024=true := by decide +kernel
theorem src4032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4032 := sourceExtend h (src4024 h) ok4024
end FiveSorted
