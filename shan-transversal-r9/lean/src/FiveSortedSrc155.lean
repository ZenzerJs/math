import FiveSortedSrc154

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9920 : Array Src := #[.base (.forbidden [(2,96),(0,132),(3,258),(1,513)]),.base (.forbidden [(2,96),(1,132),(0,258),(3,513)]),.base (.forbidden [(2,96),(1,132),(3,258),(0,513)]),.base (.forbidden [(3,96),(0,132),(1,258),(2,513)]),.base (.forbidden [(3,96),(0,132),(2,258),(1,513)]),.order 0 1 130 129,.order 0 1 132 129,.order 0 1 136 129]
private theorem ok9920 : sourceBatch canon pool i pins db 9920 t9920=true := by decide +kernel
theorem src9928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9928 := sourceExtend h (src9920 h) ok9920
private def t9928 : Array Src := #[.order 0 1 144 129,.order 0 1 160 129,.order 0 1 192 129,.order 0 1 384 129,.order 0 1 640 129,.order 0 1 132 130,.order 0 1 136 130,.order 0 1 144 130]
private theorem ok9928 : sourceBatch canon pool i pins db 9928 t9928=true := by decide +kernel
theorem src9936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9936 := sourceExtend h (src9928 h) ok9928
private def t9936 : Array Src := #[.order 0 1 160 130,.order 0 1 192 130,.order 0 1 384 130,.order 0 1 640 130,.order 0 1 136 132,.order 0 1 144 132,.order 0 1 160 132,.order 0 1 192 132]
private theorem ok9936 : sourceBatch canon pool i pins db 9936 t9936=true := by decide +kernel
theorem src9944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9944 := sourceExtend h (src9936 h) ok9936
private def t9944 : Array Src := #[.order 0 1 384 132,.order 0 1 640 132,.order 0 1 144 136,.order 0 1 160 136,.order 0 1 192 136,.order 0 1 384 136,.order 0 1 640 136,.order 0 1 160 144]
private theorem ok9944 : sourceBatch canon pool i pins db 9944 t9944=true := by decide +kernel
theorem src9952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9952 := sourceExtend h (src9944 h) ok9944
private def t9952 : Array Src := #[.order 0 1 192 144,.order 0 1 384 144,.order 0 1 640 144,.order 0 1 192 160,.order 0 1 384 160,.order 0 1 640 160,.order 0 1 384 192,.order 0 1 640 192]
private theorem ok9952 : sourceBatch canon pool i pins db 9952 t9952=true := by decide +kernel
theorem src9960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9960 := sourceExtend h (src9952 h) ok9952
private def t9960 : Array Src := #[.order 0 1 640 384,.order 0 2 130 129,.order 0 2 132 129,.order 0 2 136 129,.order 0 2 144 129,.order 0 2 160 129,.order 0 2 192 129,.order 0 2 384 129]
private theorem ok9960 : sourceBatch canon pool i pins db 9960 t9960=true := by decide +kernel
theorem src9968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9968 := sourceExtend h (src9960 h) ok9960
private def t9968 : Array Src := #[.order 0 2 132 130,.order 0 2 136 130,.order 0 2 144 130,.order 0 2 160 130,.order 0 2 192 130,.order 0 2 384 130,.order 0 2 640 130,.order 0 2 136 132]
private theorem ok9968 : sourceBatch canon pool i pins db 9968 t9968=true := by decide +kernel
theorem src9976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9976 := sourceExtend h (src9968 h) ok9968
private def t9976 : Array Src := #[.order 0 2 144 132,.order 0 2 160 132,.order 0 2 192 132,.order 0 2 384 132,.order 0 2 640 132,.order 0 2 144 136,.order 0 2 160 136,.order 0 2 192 136]
private theorem ok9976 : sourceBatch canon pool i pins db 9976 t9976=true := by decide +kernel
theorem src9984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9984 := sourceExtend h (src9976 h) ok9976
end FiveSorted
