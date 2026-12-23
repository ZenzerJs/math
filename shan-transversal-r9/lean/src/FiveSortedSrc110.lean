import FiveSortedSrc109

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7040 : Array Src := #[.base (.forbidden [(0,132),(3,257),(2,528)]),.base (.forbidden [(1,132),(0,257),(2,528)]),.base (.forbidden [(1,132),(0,257),(3,528)]),.base (.forbidden [(1,132),(2,257),(0,528)]),.base (.forbidden [(1,132),(2,257),(3,528)]),.base (.forbidden [(1,132),(3,257),(0,528)]),.base (.forbidden [(1,132),(3,257),(2,528)]),.base (.forbidden [(2,132),(1,257),(0,528)])]
private theorem ok7040 : sourceBatch canon pool i pins db 7040 t7040=true := by decide +kernel
theorem src7048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7048 := sourceExtend h (src7040 h) ok7040
private def t7048 : Array Src := #[.base (.forbidden [(2,132),(1,257),(3,528)]),.base (.forbidden [(2,132),(3,257),(0,528)]),.base (.forbidden [(2,132),(3,257),(1,528)]),.base (.forbidden [(3,132),(1,257),(2,528)]),.base (.forbidden [(0,132),(1,257),(2,576)]),.base (.forbidden [(0,132),(1,257),(3,576)]),.base (.forbidden [(0,132),(2,257),(1,576)]),.base (.forbidden [(0,132),(2,257),(3,576)])]
private theorem ok7048 : sourceBatch canon pool i pins db 7048 t7048=true := by decide +kernel
theorem src7056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7056 := sourceExtend h (src7048 h) ok7048
private def t7056 : Array Src := #[.base (.forbidden [(0,132),(3,257),(1,576)]),.base (.forbidden [(0,132),(3,257),(2,576)]),.base (.forbidden [(1,132),(0,257),(2,576)]),.base (.forbidden [(1,132),(0,257),(3,576)]),.base (.forbidden [(1,132),(2,257),(0,576)]),.base (.forbidden [(1,132),(2,257),(3,576)]),.base (.forbidden [(1,132),(3,257),(0,576)]),.base (.forbidden [(1,132),(3,257),(2,576)])]
private theorem ok7056 : sourceBatch canon pool i pins db 7056 t7056=true := by decide +kernel
theorem src7064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7064 := sourceExtend h (src7056 h) ok7056
private def t7064 : Array Src := #[.base (.forbidden [(2,132),(1,257),(0,576)]),.base (.forbidden [(2,132),(1,257),(3,576)]),.base (.forbidden [(2,132),(3,257),(0,576)]),.base (.forbidden [(2,132),(3,257),(1,576)]),.base (.forbidden [(3,132),(1,257),(2,576)]),.base (.forbidden [(3,132),(2,257),(0,576)]),.base (.forbidden [(3,132),(2,257),(1,576)]),.base (.forbidden [(0,132),(1,258),(2,520)])]
private theorem ok7064 : sourceBatch canon pool i pins db 7064 t7064=true := by decide +kernel
theorem src7072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7072 := sourceExtend h (src7064 h) ok7064
private def t7072 : Array Src := #[.base (.forbidden [(0,132),(1,258),(3,520)]),.base (.forbidden [(0,132),(2,258),(1,520)]),.base (.forbidden [(0,132),(2,258),(3,520)]),.base (.forbidden [(0,132),(3,258),(1,520)]),.base (.forbidden [(0,132),(3,258),(2,520)]),.base (.forbidden [(1,132),(0,258),(2,520)]),.base (.forbidden [(1,132),(0,258),(3,520)]),.base (.forbidden [(1,132),(2,258),(0,520)])]
private theorem ok7072 : sourceBatch canon pool i pins db 7072 t7072=true := by decide +kernel
theorem src7080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7080 := sourceExtend h (src7072 h) ok7072
private def t7080 : Array Src := #[.base (.forbidden [(1,132),(2,258),(3,520)]),.base (.forbidden [(1,132),(3,258),(0,520)]),.base (.forbidden [(1,132),(3,258),(2,520)]),.base (.forbidden [(2,132),(0,258),(1,520)]),.base (.forbidden [(2,132),(0,258),(3,520)]),.base (.forbidden [(2,132),(1,258),(0,520)]),.base (.forbidden [(2,132),(1,258),(3,520)]),.base (.forbidden [(2,132),(3,258),(0,520)])]
private theorem ok7080 : sourceBatch canon pool i pins db 7080 t7080=true := by decide +kernel
theorem src7088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7088 := sourceExtend h (src7080 h) ok7080
private def t7088 : Array Src := #[.base (.forbidden [(2,132),(3,258),(1,520)]),.base (.forbidden [(3,132),(1,258),(0,520)]),.base (.forbidden [(3,132),(2,258),(0,520)]),.base (.forbidden [(0,132),(1,258),(2,576)]),.base (.forbidden [(0,132),(1,258),(3,576)]),.base (.forbidden [(0,132),(2,258),(1,576)]),.base (.forbidden [(0,132),(2,258),(3,576)]),.base (.forbidden [(0,132),(3,258),(1,576)])]
private theorem ok7088 : sourceBatch canon pool i pins db 7088 t7088=true := by decide +kernel
theorem src7096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7096 := sourceExtend h (src7088 h) ok7088
private def t7096 : Array Src := #[.base (.forbidden [(0,132),(3,258),(2,576)]),.base (.forbidden [(1,132),(0,258),(2,576)]),.base (.forbidden [(1,132),(0,258),(3,576)]),.base (.forbidden [(1,132),(2,258),(0,576)]),.base (.forbidden [(1,132),(2,258),(3,576)]),.base (.forbidden [(1,132),(3,258),(0,576)]),.base (.forbidden [(1,132),(3,258),(2,576)]),.base (.forbidden [(2,132),(0,258),(1,576)])]
private theorem ok7096 : sourceBatch canon pool i pins db 7096 t7096=true := by decide +kernel
theorem src7104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7104 := sourceExtend h (src7096 h) ok7096
end FiveSorted
