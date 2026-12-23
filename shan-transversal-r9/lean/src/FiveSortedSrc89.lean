import FiveSortedSrc88

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5696 : Array Src := #[.base (.forbidden [(1,68),(2,258),(0,520)]),.base (.forbidden [(1,68),(2,258),(3,520)]),.base (.forbidden [(1,68),(3,258),(0,520)]),.base (.forbidden [(1,68),(3,258),(2,520)]),.base (.forbidden [(2,68),(0,258),(1,520)]),.base (.forbidden [(2,68),(0,258),(3,520)]),.base (.forbidden [(2,68),(1,258),(0,520)]),.base (.forbidden [(2,68),(1,258),(3,520)])]
private theorem ok5696 : sourceBatch canon pool i pins db 5696 t5696=true := by decide +kernel
theorem src5704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5704 := sourceExtend h (src5696 h) ok5696
private def t5704 : Array Src := #[.base (.forbidden [(2,68),(3,258),(0,520)]),.base (.forbidden [(2,68),(3,258),(1,520)]),.base (.forbidden [(3,68),(0,258),(1,520)]),.base (.forbidden [(3,68),(0,258),(2,520)]),.base (.forbidden [(3,68),(1,258),(0,520)]),.base (.forbidden [(3,68),(1,258),(2,520)]),.base (.forbidden [(3,68),(2,258),(0,520)]),.base (.forbidden [(3,68),(2,258),(1,520)])]
private theorem ok5704 : sourceBatch canon pool i pins db 5704 t5704=true := by decide +kernel
theorem src5712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5712 := sourceExtend h (src5704 h) ok5704
private def t5712 : Array Src := #[.base (.forbidden [(0,68),(1,258),(3,640)]),.base (.forbidden [(0,68),(2,258),(3,640)]),.base (.forbidden [(1,68),(0,258),(3,640)]),.base (.forbidden [(1,68),(2,258),(3,640)]),.base (.forbidden [(2,68),(0,258),(3,640)]),.base (.forbidden [(2,68),(1,258),(3,640)]),.base (.forbidden [(0,68),(1,264),(2,514)]),.base (.forbidden [(0,68),(1,264),(3,514)])]
private theorem ok5712 : sourceBatch canon pool i pins db 5712 t5712=true := by decide +kernel
theorem src5720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5720 := sourceExtend h (src5712 h) ok5712
private def t5720 : Array Src := #[.base (.forbidden [(0,68),(2,264),(3,514)]),.base (.forbidden [(0,68),(3,264),(1,514)]),.base (.forbidden [(0,68),(3,264),(2,514)]),.base (.forbidden [(1,68),(0,264),(2,514)]),.base (.forbidden [(1,68),(0,264),(3,514)]),.base (.forbidden [(1,68),(2,264),(0,514)]),.base (.forbidden [(1,68),(2,264),(3,514)]),.base (.forbidden [(1,68),(3,264),(0,514)])]
private theorem ok5720 : sourceBatch canon pool i pins db 5720 t5720=true := by decide +kernel
theorem src5728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5728 := sourceExtend h (src5720 h) ok5720
private def t5728 : Array Src := #[.base (.forbidden [(1,68),(3,264),(2,514)]),.base (.forbidden [(2,68),(0,264),(1,514)]),.base (.forbidden [(2,68),(0,264),(3,514)]),.base (.forbidden [(2,68),(1,264),(0,514)]),.base (.forbidden [(2,68),(1,264),(3,514)]),.base (.forbidden [(2,68),(3,264),(0,514)]),.base (.forbidden [(2,68),(3,264),(1,514)]),.base (.forbidden [(3,68),(0,264),(1,514)])]
private theorem ok5728 : sourceBatch canon pool i pins db 5728 t5728=true := by decide +kernel
theorem src5736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5736 := sourceExtend h (src5728 h) ok5728
private def t5736 : Array Src := #[.base (.forbidden [(3,68),(0,264),(2,514)]),.base (.forbidden [(3,68),(1,264),(0,514)]),.base (.forbidden [(3,68),(1,264),(2,514)]),.base (.forbidden [(3,68),(2,264),(0,514)]),.base (.forbidden [(3,68),(2,264),(1,514)]),.base (.forbidden [(0,68),(1,264),(3,640)]),.base (.forbidden [(0,68),(2,264),(3,640)]),.base (.forbidden [(1,68),(0,264),(3,640)])]
private theorem ok5736 : sourceBatch canon pool i pins db 5736 t5736=true := by decide +kernel
theorem src5744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5744 := sourceExtend h (src5736 h) ok5736
private def t5744 : Array Src := #[.base (.forbidden [(1,68),(2,264),(3,640)]),.base (.forbidden [(2,68),(0,264),(3,640)]),.base (.forbidden [(2,68),(1,264),(3,640)]),.base (.forbidden [(0,68),(1,272),(2,513)]),.base (.forbidden [(0,68),(1,272),(3,513)]),.base (.forbidden [(0,68),(2,272),(1,513)]),.base (.forbidden [(0,68),(2,272),(3,513)]),.base (.forbidden [(0,68),(3,272),(1,513)])]
private theorem ok5744 : sourceBatch canon pool i pins db 5744 t5744=true := by decide +kernel
theorem src5752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5752 := sourceExtend h (src5744 h) ok5744
private def t5752 : Array Src := #[.base (.forbidden [(0,68),(3,272),(2,513)]),.base (.forbidden [(1,68),(0,272),(2,513)]),.base (.forbidden [(1,68),(0,272),(3,513)]),.base (.forbidden [(1,68),(2,272),(3,513)]),.base (.forbidden [(1,68),(3,272),(0,513)]),.base (.forbidden [(1,68),(3,272),(2,513)]),.base (.forbidden [(2,68),(0,272),(1,513)]),.base (.forbidden [(2,68),(0,272),(3,513)])]
private theorem ok5752 : sourceBatch canon pool i pins db 5752 t5752=true := by decide +kernel
theorem src5760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5760 := sourceExtend h (src5752 h) ok5752
end FiveSorted
