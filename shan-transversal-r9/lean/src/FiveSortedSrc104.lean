import FiveSortedSrc103

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6656 : Array Src := #[.base (.forbidden [(3,96),(2,257),(0,520)]),.base (.forbidden [(3,96),(2,257),(1,520)]),.base (.forbidden [(0,96),(1,257),(3,640)]),.base (.forbidden [(0,96),(2,257),(3,640)]),.base (.forbidden [(1,96),(0,257),(3,640)]),.base (.forbidden [(1,96),(2,257),(3,640)]),.base (.forbidden [(2,96),(0,257),(3,640)]),.base (.forbidden [(2,96),(1,257),(3,640)])]
private theorem ok6656 : sourceBatch canon pool i pins db 6656 t6656=true := by decide +kernel
theorem src6664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6664 := sourceExtend h (src6656 h) ok6656
private def t6664 : Array Src := #[.base (.forbidden [(0,96),(1,258),(2,528)]),.base (.forbidden [(0,96),(1,258),(3,528)]),.base (.forbidden [(0,96),(2,258),(1,528)]),.base (.forbidden [(0,96),(2,258),(3,528)]),.base (.forbidden [(0,96),(3,258),(1,528)]),.base (.forbidden [(0,96),(3,258),(2,528)]),.base (.forbidden [(1,96),(0,258),(2,528)]),.base (.forbidden [(1,96),(0,258),(3,528)])]
private theorem ok6664 : sourceBatch canon pool i pins db 6664 t6664=true := by decide +kernel
theorem src6672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6672 := sourceExtend h (src6664 h) ok6664
private def t6672 : Array Src := #[.base (.forbidden [(1,96),(2,258),(0,528)]),.base (.forbidden [(1,96),(2,258),(3,528)]),.base (.forbidden [(1,96),(3,258),(0,528)]),.base (.forbidden [(1,96),(3,258),(2,528)]),.base (.forbidden [(2,96),(0,258),(1,528)]),.base (.forbidden [(2,96),(0,258),(3,528)]),.base (.forbidden [(2,96),(1,258),(3,528)]),.base (.forbidden [(2,96),(3,258),(0,528)])]
private theorem ok6672 : sourceBatch canon pool i pins db 6672 t6672=true := by decide +kernel
theorem src6680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6680 := sourceExtend h (src6672 h) ok6672
private def t6680 : Array Src := #[.base (.forbidden [(2,96),(3,258),(1,528)]),.base (.forbidden [(3,96),(0,258),(1,528)]),.base (.forbidden [(3,96),(0,258),(2,528)]),.base (.forbidden [(3,96),(1,258),(0,528)]),.base (.forbidden [(3,96),(1,258),(2,528)]),.base (.forbidden [(3,96),(2,258),(0,528)]),.base (.forbidden [(3,96),(2,258),(1,528)]),.base (.forbidden [(0,96),(1,258),(3,640)])]
private theorem ok6680 : sourceBatch canon pool i pins db 6680 t6680=true := by decide +kernel
theorem src6688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6688 := sourceExtend h (src6680 h) ok6680
private def t6688 : Array Src := #[.base (.forbidden [(0,96),(2,258),(3,640)]),.base (.forbidden [(1,96),(0,258),(3,640)]),.base (.forbidden [(1,96),(2,258),(3,640)]),.base (.forbidden [(2,96),(0,258),(3,640)]),.base (.forbidden [(2,96),(1,258),(3,640)]),.base (.forbidden [(0,96),(1,264),(2,513)]),.base (.forbidden [(0,96),(1,264),(3,513)]),.base (.forbidden [(0,96),(2,264),(1,513)])]
private theorem ok6688 : sourceBatch canon pool i pins db 6688 t6688=true := by decide +kernel
theorem src6696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6696 := sourceExtend h (src6688 h) ok6688
private def t6696 : Array Src := #[.base (.forbidden [(0,96),(2,264),(3,513)]),.base (.forbidden [(0,96),(3,264),(1,513)]),.base (.forbidden [(0,96),(3,264),(2,513)]),.base (.forbidden [(1,96),(0,264),(2,513)]),.base (.forbidden [(1,96),(0,264),(3,513)]),.base (.forbidden [(1,96),(2,264),(0,513)]),.base (.forbidden [(1,96),(2,264),(3,513)]),.base (.forbidden [(1,96),(3,264),(0,513)])]
private theorem ok6696 : sourceBatch canon pool i pins db 6696 t6696=true := by decide +kernel
theorem src6704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6704 := sourceExtend h (src6696 h) ok6696
private def t6704 : Array Src := #[.base (.forbidden [(1,96),(3,264),(2,513)]),.base (.forbidden [(2,96),(0,264),(1,513)]),.base (.forbidden [(2,96),(0,264),(3,513)]),.base (.forbidden [(2,96),(1,264),(0,513)]),.base (.forbidden [(2,96),(1,264),(3,513)]),.base (.forbidden [(2,96),(3,264),(0,513)]),.base (.forbidden [(2,96),(3,264),(1,513)]),.base (.forbidden [(3,96),(0,264),(1,513)])]
private theorem ok6704 : sourceBatch canon pool i pins db 6704 t6704=true := by decide +kernel
theorem src6712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6712 := sourceExtend h (src6704 h) ok6704
private def t6712 : Array Src := #[.base (.forbidden [(3,96),(0,264),(2,513)]),.base (.forbidden [(3,96),(1,264),(2,513)]),.base (.forbidden [(3,96),(2,264),(0,513)]),.base (.forbidden [(3,96),(2,264),(1,513)]),.base (.forbidden [(0,96),(1,264),(3,640)]),.base (.forbidden [(0,96),(2,264),(3,640)]),.base (.forbidden [(1,96),(0,264),(3,640)]),.base (.forbidden [(1,96),(2,264),(3,640)])]
private theorem ok6712 : sourceBatch canon pool i pins db 6712 t6712=true := by decide +kernel
theorem src6720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6720 := sourceExtend h (src6712 h) ok6712
end FiveSorted
