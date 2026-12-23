import FiveSortedSrc110

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7104 : Array Src := #[.base (.forbidden [(2,132),(0,258),(3,576)]),.base (.forbidden [(2,132),(1,258),(0,576)]),.base (.forbidden [(2,132),(1,258),(3,576)]),.base (.forbidden [(2,132),(3,258),(0,576)]),.base (.forbidden [(2,132),(3,258),(1,576)]),.base (.forbidden [(3,132),(0,258),(2,576)]),.base (.forbidden [(3,132),(2,258),(0,576)]),.base (.forbidden [(0,132),(1,264),(2,514)])]
private theorem ok7104 : sourceBatch canon pool i pins db 7104 t7104=true := by decide +kernel
theorem src7112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7112 := sourceExtend h (src7104 h) ok7104
private def t7112 : Array Src := #[.base (.forbidden [(0,132),(1,264),(3,514)]),.base (.forbidden [(0,132),(2,264),(1,514)]),.base (.forbidden [(0,132),(2,264),(3,514)]),.base (.forbidden [(0,132),(3,264),(1,514)]),.base (.forbidden [(0,132),(3,264),(2,514)]),.base (.forbidden [(1,132),(0,264),(2,514)]),.base (.forbidden [(1,132),(0,264),(3,514)]),.base (.forbidden [(1,132),(2,264),(0,514)])]
private theorem ok7112 : sourceBatch canon pool i pins db 7112 t7112=true := by decide +kernel
theorem src7120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7120 := sourceExtend h (src7112 h) ok7112
private def t7120 : Array Src := #[.base (.forbidden [(1,132),(2,264),(3,514)]),.base (.forbidden [(1,132),(3,264),(0,514)]),.base (.forbidden [(1,132),(3,264),(2,514)]),.base (.forbidden [(2,132),(0,264),(1,514)]),.base (.forbidden [(2,132),(0,264),(3,514)]),.base (.forbidden [(2,132),(1,264),(0,514)]),.base (.forbidden [(2,132),(1,264),(3,514)]),.base (.forbidden [(2,132),(3,264),(0,514)])]
private theorem ok7120 : sourceBatch canon pool i pins db 7120 t7120=true := by decide +kernel
theorem src7128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7128 := sourceExtend h (src7120 h) ok7120
private def t7128 : Array Src := #[.base (.forbidden [(0,132),(1,264),(2,528)]),.base (.forbidden [(0,132),(1,264),(3,528)]),.base (.forbidden [(0,132),(2,264),(1,528)]),.base (.forbidden [(0,132),(2,264),(3,528)]),.base (.forbidden [(0,132),(3,264),(1,528)]),.base (.forbidden [(0,132),(3,264),(2,528)]),.base (.forbidden [(1,132),(0,264),(2,528)]),.base (.forbidden [(1,132),(0,264),(3,528)])]
private theorem ok7128 : sourceBatch canon pool i pins db 7128 t7128=true := by decide +kernel
theorem src7136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7136 := sourceExtend h (src7128 h) ok7128
private def t7136 : Array Src := #[.base (.forbidden [(1,132),(2,264),(0,528)]),.base (.forbidden [(1,132),(2,264),(3,528)]),.base (.forbidden [(1,132),(3,264),(0,528)]),.base (.forbidden [(1,132),(3,264),(2,528)]),.base (.forbidden [(2,132),(0,264),(1,528)]),.base (.forbidden [(2,132),(0,264),(3,528)]),.base (.forbidden [(2,132),(1,264),(0,528)]),.base (.forbidden [(2,132),(1,264),(3,528)])]
private theorem ok7136 : sourceBatch canon pool i pins db 7136 t7136=true := by decide +kernel
theorem src7144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7144 := sourceExtend h (src7136 h) ok7136
private def t7144 : Array Src := #[.base (.forbidden [(2,132),(3,264),(0,528)]),.base (.forbidden [(2,132),(3,264),(1,528)]),.base (.forbidden [(3,132),(0,264),(2,528)]),.base (.forbidden [(3,132),(1,264),(2,528)]),.base (.forbidden [(0,132),(1,264),(2,544)]),.base (.forbidden [(0,132),(1,264),(3,544)]),.base (.forbidden [(0,132),(2,264),(1,544)]),.base (.forbidden [(0,132),(2,264),(3,544)])]
private theorem ok7144 : sourceBatch canon pool i pins db 7144 t7144=true := by decide +kernel
theorem src7152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7152 := sourceExtend h (src7144 h) ok7144
private def t7152 : Array Src := #[.base (.forbidden [(0,132),(3,264),(1,544)]),.base (.forbidden [(0,132),(3,264),(2,544)]),.base (.forbidden [(1,132),(0,264),(2,544)]),.base (.forbidden [(1,132),(0,264),(3,544)]),.base (.forbidden [(1,132),(2,264),(0,544)]),.base (.forbidden [(1,132),(2,264),(3,544)]),.base (.forbidden [(1,132),(3,264),(0,544)]),.base (.forbidden [(1,132),(3,264),(2,544)])]
private theorem ok7152 : sourceBatch canon pool i pins db 7152 t7152=true := by decide +kernel
theorem src7160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7160 := sourceExtend h (src7152 h) ok7152
private def t7160 : Array Src := #[.base (.forbidden [(2,132),(0,264),(1,544)]),.base (.forbidden [(2,132),(0,264),(3,544)]),.base (.forbidden [(2,132),(1,264),(0,544)]),.base (.forbidden [(2,132),(1,264),(3,544)]),.base (.forbidden [(2,132),(3,264),(0,544)]),.base (.forbidden [(2,132),(3,264),(1,544)]),.base (.forbidden [(0,132),(1,264),(2,576)]),.base (.forbidden [(0,132),(1,264),(3,576)])]
private theorem ok7160 : sourceBatch canon pool i pins db 7160 t7160=true := by decide +kernel
theorem src7168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7168 := sourceExtend h (src7160 h) ok7160
end FiveSorted
