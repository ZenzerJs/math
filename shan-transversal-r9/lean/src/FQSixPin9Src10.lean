import FQSixPin9Src9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin9
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t640 : Array Src := #[.base (.forbidden [(0,144),(2,544),(3,257)]),.base (.forbidden [(0,144),(2,544),(3,258)]),.base (.forbidden [(0,513),(1,260),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,260)]),.base (.forbidden [(0,144),(2,544),(3,260)]),.base (.forbidden [(0,513),(1,264),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,264)]),.base (.forbidden [(0,144),(1,264),(2,544)])]
private theorem ok640 : sourceBatch canon pool i pins db 640 t640=true := by decide +kernel
theorem src648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 648 := sourceExtend h (src640 h) ok640
private def t648 : Array Src := #[.base (.forbidden [(0,144),(2,544),(3,264)]),.base (.forbidden [(0,513),(1,288),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,288)]),.base (.forbidden [(0,513),(1,320),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,320)]),.base (.forbidden [(0,160),(1,528),(3,257)]),.base (.forbidden [(0,513),(1,160),(2,258)]),.base (.forbidden [(0,513),(1,160),(3,258)])]
private theorem ok648 : sourceBatch canon pool i pins db 648 t648=true := by decide +kernel
theorem src656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 656 := sourceExtend h (src648 h) ok648
private def t656 : Array Src := #[.base (.forbidden [(0,160),(1,528),(2,258)]),.base (.forbidden [(0,160),(1,528),(3,258)]),.base (.forbidden [(0,160),(1,528),(3,260)]),.base (.forbidden [(0,513),(1,160),(2,264)]),.base (.forbidden [(0,513),(1,160),(3,264)]),.base (.forbidden [(0,160),(1,528),(2,264)]),.base (.forbidden [(0,160),(1,528),(3,264)]),.base (.forbidden [(0,513),(1,160),(3,272)])]
private theorem ok656 : sourceBatch canon pool i pins db 656 t656=true := by decide +kernel
theorem src664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 664 := sourceExtend h (src656 h) ok656
private def t664 : Array Src := #[.base (.forbidden [(0,513),(1,160),(2,320)]),.base (.forbidden [(0,513),(1,160),(3,320)]),.base (.forbidden [(0,192),(1,528),(3,257)]),.base (.forbidden [(1,528),(2,192),(3,257)]),.base (.forbidden [(1,192),(2,544),(3,257)]),.base (.forbidden [(0,513),(1,192),(3,258)]),.base (.forbidden [(0,513),(1,258),(2,192)]),.base (.forbidden [(0,513),(2,192),(3,258)])]
private theorem ok664 : sourceBatch canon pool i pins db 664 t664=true := by decide +kernel
theorem src672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 672 := sourceExtend h (src664 h) ok664
private def t672 : Array Src := #[.base (.forbidden [(0,192),(1,528),(2,258)]),.base (.forbidden [(0,192),(1,528),(3,258)]),.base (.forbidden [(0,258),(1,528),(2,192)]),.base (.forbidden [(0,192),(1,258),(2,544)]),.base (.forbidden [(0,258),(1,192),(2,544)]),.base (.forbidden [(0,513),(1,192),(3,260)]),.base (.forbidden [(0,513),(1,260),(2,192)]),.base (.forbidden [(0,513),(2,192),(3,260)])]
private theorem ok672 : sourceBatch canon pool i pins db 672 t672=true := by decide +kernel
theorem src680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 680 := sourceExtend h (src672 h) ok672
private def t680 : Array Src := #[.base (.forbidden [(0,192),(1,528),(2,260)]),.base (.forbidden [(0,192),(1,528),(3,260)]),.base (.forbidden [(0,260),(1,528),(2,192)]),.base (.forbidden [(0,192),(1,260),(2,544)]),.base (.forbidden [(0,260),(1,192),(2,544)]),.base (.forbidden [(0,192),(1,528),(2,264)]),.base (.forbidden [(0,192),(1,528),(3,264)]),.base (.forbidden [(0,264),(1,528),(2,192)])]
private theorem ok680 : sourceBatch canon pool i pins db 680 t680=true := by decide +kernel
theorem src688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 688 := sourceExtend h (src680 h) ok680
private def t688 : Array Src := #[.base (.forbidden [(1,528),(2,192),(3,264)]),.base (.forbidden [(0,192),(1,264),(2,544)]),.base (.forbidden [(0,264),(1,192),(2,544)]),.base (.forbidden [(1,192),(2,544),(3,264)]),.base (.forbidden [(0,513),(1,192),(3,272)]),.base (.forbidden [(0,513),(2,192),(3,272)]),.base (.forbidden [(0,513),(1,192),(3,288)]),.base (.forbidden [(0,513),(2,192),(3,288)])]
private theorem ok688 : sourceBatch canon pool i pins db 688 t688=true := by decide +kernel
theorem src696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 696 := sourceExtend h (src688 h) ok688
private def t696 : Array Src := #[.base (.given (0,513)),.base (.given (1,528)),.base (.given (2,544)),.base (.given (3,640))]
private theorem ok696 : sourceBatch canon pool i pins db 696 t696=true := by decide +kernel
theorem src700 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 700 := sourceExtend h (src696 h) ok696
end FQSixPin9
