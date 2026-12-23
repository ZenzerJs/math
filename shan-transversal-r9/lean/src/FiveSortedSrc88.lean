import FiveSortedSrc87

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5632 : Array Src := #[.base (.forbidden [(2,68),(1,144),(3,513)]),.base (.forbidden [(2,68),(3,144),(1,513)]),.base (.forbidden [(3,68),(0,144),(1,513)]),.base (.forbidden [(3,68),(0,144),(2,513)]),.base (.forbidden [(3,68),(1,144),(0,513)]),.base (.forbidden [(3,68),(1,144),(2,513)]),.base (.forbidden [(3,68),(2,144),(0,513)]),.base (.forbidden [(3,68),(2,144),(1,513)])]
private theorem ok5632 : sourceBatch canon pool i pins db 5632 t5632=true := by decide +kernel
theorem src5640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5640 := sourceExtend h (src5632 h) ok5632
private def t5640 : Array Src := #[.base (.forbidden [(0,68),(1,144),(2,768)]),.base (.forbidden [(0,68),(1,144),(3,768)]),.base (.forbidden [(0,68),(2,144),(1,768)]),.base (.forbidden [(0,68),(2,144),(3,768)]),.base (.forbidden [(0,68),(3,144),(1,768)]),.base (.forbidden [(1,68),(0,144),(2,768)]),.base (.forbidden [(1,68),(2,144),(0,768)]),.base (.forbidden [(1,68),(2,144),(3,768)])]
private theorem ok5640 : sourceBatch canon pool i pins db 5640 t5640=true := by decide +kernel
theorem src5648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5648 := sourceExtend h (src5640 h) ok5640
private def t5648 : Array Src := #[.base (.forbidden [(2,68),(0,144),(1,768)]),.base (.forbidden [(2,68),(1,144),(0,768)]),.base (.forbidden [(2,68),(1,144),(3,768)]),.base (.forbidden [(2,68),(3,144),(0,768)]),.base (.forbidden [(2,68),(3,144),(1,768)]),.base (.forbidden [(3,68),(0,144),(1,768)]),.base (.forbidden [(3,68),(0,144),(2,768)]),.base (.forbidden [(3,68),(1,144),(0,768)])]
private theorem ok5648 : sourceBatch canon pool i pins db 5648 t5648=true := by decide +kernel
theorem src5656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5656 := sourceExtend h (src5648 h) ok5648
private def t5656 : Array Src := #[.base (.forbidden [(3,68),(1,144),(2,768)]),.base (.forbidden [(3,68),(2,144),(0,768)]),.base (.forbidden [(3,68),(2,144),(1,768)]),.base (.forbidden [(0,68),(1,257),(2,528)]),.base (.forbidden [(0,68),(1,257),(3,528)]),.base (.forbidden [(0,68),(2,257),(1,528)]),.base (.forbidden [(0,68),(2,257),(3,528)]),.base (.forbidden [(0,68),(3,257),(1,528)])]
private theorem ok5656 : sourceBatch canon pool i pins db 5656 t5656=true := by decide +kernel
theorem src5664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5664 := sourceExtend h (src5656 h) ok5656
private def t5664 : Array Src := #[.base (.forbidden [(0,68),(3,257),(2,528)]),.base (.forbidden [(1,68),(0,257),(3,528)]),.base (.forbidden [(1,68),(2,257),(0,528)]),.base (.forbidden [(1,68),(2,257),(3,528)]),.base (.forbidden [(1,68),(3,257),(0,528)]),.base (.forbidden [(1,68),(3,257),(2,528)]),.base (.forbidden [(2,68),(0,257),(1,528)]),.base (.forbidden [(2,68),(0,257),(3,528)])]
private theorem ok5664 : sourceBatch canon pool i pins db 5664 t5664=true := by decide +kernel
theorem src5672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5672 := sourceExtend h (src5664 h) ok5664
private def t5672 : Array Src := #[.base (.forbidden [(2,68),(1,257),(0,528)]),.base (.forbidden [(2,68),(1,257),(3,528)]),.base (.forbidden [(2,68),(3,257),(0,528)]),.base (.forbidden [(2,68),(3,257),(1,528)]),.base (.forbidden [(3,68),(0,257),(1,528)]),.base (.forbidden [(3,68),(0,257),(2,528)]),.base (.forbidden [(3,68),(1,257),(0,528)]),.base (.forbidden [(3,68),(1,257),(2,528)])]
private theorem ok5672 : sourceBatch canon pool i pins db 5672 t5672=true := by decide +kernel
theorem src5680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5680 := sourceExtend h (src5672 h) ok5672
private def t5680 : Array Src := #[.base (.forbidden [(3,68),(2,257),(0,528)]),.base (.forbidden [(3,68),(2,257),(1,528)]),.base (.forbidden [(0,68),(1,257),(3,640)]),.base (.forbidden [(0,68),(2,257),(3,640)]),.base (.forbidden [(1,68),(0,257),(3,640)]),.base (.forbidden [(1,68),(2,257),(3,640)]),.base (.forbidden [(2,68),(0,257),(3,640)]),.base (.forbidden [(2,68),(1,257),(3,640)])]
private theorem ok5680 : sourceBatch canon pool i pins db 5680 t5680=true := by decide +kernel
theorem src5688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5688 := sourceExtend h (src5680 h) ok5680
private def t5688 : Array Src := #[.base (.forbidden [(0,68),(1,258),(2,520)]),.base (.forbidden [(0,68),(1,258),(3,520)]),.base (.forbidden [(0,68),(2,258),(1,520)]),.base (.forbidden [(0,68),(2,258),(3,520)]),.base (.forbidden [(0,68),(3,258),(1,520)]),.base (.forbidden [(0,68),(3,258),(2,520)]),.base (.forbidden [(1,68),(0,258),(2,520)]),.base (.forbidden [(1,68),(0,258),(3,520)])]
private theorem ok5688 : sourceBatch canon pool i pins db 5688 t5688=true := by decide +kernel
theorem src5696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5696 := sourceExtend h (src5688 h) ok5688
end FiveSorted
