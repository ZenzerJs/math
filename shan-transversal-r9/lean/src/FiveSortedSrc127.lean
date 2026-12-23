import FiveSortedSrc126

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8128 : Array Src := #[.base (.forbidden [(1,160),(0,257),(2,576)]),.base (.forbidden [(1,160),(0,257),(3,576)]),.base (.forbidden [(1,160),(2,257),(0,576)]),.base (.forbidden [(1,160),(2,257),(3,576)]),.base (.forbidden [(1,160),(3,257),(0,576)]),.base (.forbidden [(1,160),(3,257),(2,576)]),.base (.forbidden [(2,160),(0,257),(1,576)]),.base (.forbidden [(2,160),(0,257),(3,576)])]
private theorem ok8128 : sourceBatch canon pool i pins db 8128 t8128=true := by decide +kernel
theorem src8136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8136 := sourceExtend h (src8128 h) ok8128
private def t8136 : Array Src := #[.base (.forbidden [(2,160),(1,257),(0,576)]),.base (.forbidden [(2,160),(1,257),(3,576)]),.base (.forbidden [(2,160),(3,257),(0,576)]),.base (.forbidden [(2,160),(3,257),(1,576)]),.base (.forbidden [(3,160),(0,257),(2,576)]),.base (.forbidden [(3,160),(1,257),(0,576)]),.base (.forbidden [(3,160),(1,257),(2,576)]),.base (.forbidden [(3,160),(2,257),(0,576)])]
private theorem ok8136 : sourceBatch canon pool i pins db 8136 t8136=true := by decide +kernel
theorem src8144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8144 := sourceExtend h (src8136 h) ok8136
private def t8144 : Array Src := #[.base (.forbidden [(3,160),(2,257),(1,576)]),.base (.forbidden [(0,160),(1,258),(2,528)]),.base (.forbidden [(0,160),(3,258),(1,528)]),.base (.forbidden [(1,160),(0,258),(2,528)]),.base (.forbidden [(1,160),(0,258),(3,528)]),.base (.forbidden [(1,160),(2,258),(0,528)]),.base (.forbidden [(1,160),(2,258),(3,528)]),.base (.forbidden [(1,160),(3,258),(0,528)])]
private theorem ok8144 : sourceBatch canon pool i pins db 8144 t8144=true := by decide +kernel
theorem src8152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8152 := sourceExtend h (src8144 h) ok8144
private def t8152 : Array Src := #[.base (.forbidden [(1,160),(3,258),(2,528)]),.base (.forbidden [(2,160),(0,258),(1,528)]),.base (.forbidden [(2,160),(0,258),(3,528)]),.base (.forbidden [(2,160),(1,258),(0,528)]),.base (.forbidden [(2,160),(1,258),(3,528)]),.base (.forbidden [(2,160),(3,258),(0,528)]),.base (.forbidden [(2,160),(3,258),(1,528)]),.base (.forbidden [(3,160),(0,258),(1,528)])]
private theorem ok8152 : sourceBatch canon pool i pins db 8152 t8152=true := by decide +kernel
theorem src8160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8160 := sourceExtend h (src8152 h) ok8152
private def t8160 : Array Src := #[.base (.forbidden [(3,160),(0,258),(2,528)]),.base (.forbidden [(3,160),(1,258),(0,528)]),.base (.forbidden [(3,160),(1,258),(2,528)]),.base (.forbidden [(3,160),(2,258),(0,528)]),.base (.forbidden [(3,160),(2,258),(1,528)]),.base (.forbidden [(0,160),(1,258),(2,576)]),.base (.forbidden [(0,160),(2,258),(3,576)]),.base (.forbidden [(0,160),(3,258),(1,576)])]
private theorem ok8160 : sourceBatch canon pool i pins db 8160 t8160=true := by decide +kernel
theorem src8168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8168 := sourceExtend h (src8160 h) ok8160
private def t8168 : Array Src := #[.base (.forbidden [(0,160),(3,258),(2,576)]),.base (.forbidden [(1,160),(0,258),(2,576)]),.base (.forbidden [(1,160),(0,258),(3,576)]),.base (.forbidden [(1,160),(2,258),(0,576)]),.base (.forbidden [(1,160),(2,258),(3,576)]),.base (.forbidden [(1,160),(3,258),(0,576)]),.base (.forbidden [(1,160),(3,258),(2,576)]),.base (.forbidden [(2,160),(0,258),(1,576)])]
private theorem ok8168 : sourceBatch canon pool i pins db 8168 t8168=true := by decide +kernel
theorem src8176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8176 := sourceExtend h (src8168 h) ok8168
private def t8176 : Array Src := #[.base (.forbidden [(2,160),(0,258),(3,576)]),.base (.forbidden [(2,160),(1,258),(0,576)]),.base (.forbidden [(2,160),(1,258),(3,576)]),.base (.forbidden [(2,160),(3,258),(0,576)]),.base (.forbidden [(2,160),(3,258),(1,576)]),.base (.forbidden [(3,160),(0,258),(1,576)]),.base (.forbidden [(3,160),(0,258),(2,576)]),.base (.forbidden [(3,160),(1,258),(0,576)])]
private theorem ok8176 : sourceBatch canon pool i pins db 8176 t8176=true := by decide +kernel
theorem src8184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8184 := sourceExtend h (src8176 h) ok8176
private def t8184 : Array Src := #[.base (.forbidden [(3,160),(1,258),(2,576)]),.base (.forbidden [(3,160),(2,258),(0,576)]),.base (.forbidden [(3,160),(2,258),(1,576)]),.base (.forbidden [(0,160),(1,260),(2,520)]),.base (.forbidden [(0,160),(3,260),(1,520)]),.base (.forbidden [(1,160),(0,260),(2,520)]),.base (.forbidden [(1,160),(0,260),(3,520)]),.base (.forbidden [(1,160),(2,260),(0,520)])]
private theorem ok8184 : sourceBatch canon pool i pins db 8184 t8184=true := by decide +kernel
theorem src8192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8192 := sourceExtend h (src8184 h) ok8184
end FiveSorted
