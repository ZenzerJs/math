import FiveSortedSrc136

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8768 : Array Src := #[.base (.forbidden [(3,192),(0,288),(2,513)]),.base (.forbidden [(3,192),(1,288),(0,513)]),.base (.forbidden [(3,192),(1,288),(2,513)]),.base (.forbidden [(3,192),(2,288),(0,513)]),.base (.forbidden [(3,192),(2,288),(1,513)]),.base (.forbidden [(1,192),(0,288),(2,514)]),.base (.forbidden [(1,192),(3,288),(0,514)]),.base (.forbidden [(1,192),(3,288),(2,514)])]
private theorem ok8768 : sourceBatch canon pool i pins db 8768 t8768=true := by decide +kernel
theorem src8776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8776 := sourceExtend h (src8768 h) ok8768
private def t8776 : Array Src := #[.base (.forbidden [(2,192),(0,288),(1,514)]),.base (.forbidden [(2,192),(0,288),(3,514)]),.base (.forbidden [(2,192),(1,288),(0,514)]),.base (.forbidden [(2,192),(1,288),(3,514)]),.base (.forbidden [(2,192),(3,288),(0,514)]),.base (.forbidden [(2,192),(3,288),(1,514)]),.base (.forbidden [(3,192),(0,288),(1,514)]),.base (.forbidden [(3,192),(0,288),(2,514)])]
private theorem ok8776 : sourceBatch canon pool i pins db 8776 t8776=true := by decide +kernel
theorem src8784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8784 := sourceExtend h (src8776 h) ok8776
private def t8784 : Array Src := #[.base (.forbidden [(3,192),(1,288),(0,514)]),.base (.forbidden [(3,192),(1,288),(2,514)]),.base (.forbidden [(3,192),(2,288),(0,514)]),.base (.forbidden [(3,192),(2,288),(1,514)]),.base (.forbidden [(1,192),(0,288),(2,520)]),.base (.forbidden [(1,192),(3,288),(0,520)]),.base (.forbidden [(1,192),(3,288),(2,520)]),.base (.forbidden [(2,192),(0,288),(1,520)])]
private theorem ok8784 : sourceBatch canon pool i pins db 8784 t8784=true := by decide +kernel
theorem src8792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8792 := sourceExtend h (src8784 h) ok8784
private def t8792 : Array Src := #[.base (.forbidden [(2,192),(0,288),(3,520)]),.base (.forbidden [(2,192),(1,288),(0,520)]),.base (.forbidden [(2,192),(1,288),(3,520)]),.base (.forbidden [(2,192),(3,288),(0,520)]),.base (.forbidden [(2,192),(3,288),(1,520)]),.base (.forbidden [(3,192),(0,288),(1,520)]),.base (.forbidden [(3,192),(0,288),(2,520)]),.base (.forbidden [(3,192),(1,288),(0,520)])]
private theorem ok8792 : sourceBatch canon pool i pins db 8792 t8792=true := by decide +kernel
theorem src8800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8800 := sourceExtend h (src8792 h) ok8792
private def t8800 : Array Src := #[.base (.forbidden [(3,192),(1,288),(2,520)]),.base (.forbidden [(3,192),(2,288),(0,520)]),.base (.forbidden [(3,192),(2,288),(1,520)]),.base (.forbidden [(1,192),(0,288),(2,528)]),.base (.forbidden [(1,192),(3,288),(0,528)]),.base (.forbidden [(1,192),(3,288),(2,528)]),.base (.forbidden [(2,192),(0,288),(1,528)]),.base (.forbidden [(2,192),(0,288),(3,528)])]
private theorem ok8800 : sourceBatch canon pool i pins db 8800 t8800=true := by decide +kernel
theorem src8808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8808 := sourceExtend h (src8800 h) ok8800
private def t8808 : Array Src := #[.base (.forbidden [(2,192),(1,288),(0,528)]),.base (.forbidden [(2,192),(1,288),(3,528)]),.base (.forbidden [(2,192),(3,288),(0,528)]),.base (.forbidden [(2,192),(3,288),(1,528)]),.base (.forbidden [(3,192),(0,288),(1,528)]),.base (.forbidden [(3,192),(0,288),(2,528)]),.base (.forbidden [(3,192),(1,288),(0,528)]),.base (.forbidden [(3,192),(1,288),(2,528)])]
private theorem ok8808 : sourceBatch canon pool i pins db 8808 t8808=true := by decide +kernel
theorem src8816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8816 := sourceExtend h (src8808 h) ok8808
private def t8816 : Array Src := #[.base (.forbidden [(3,192),(2,288),(0,528)]),.base (.forbidden [(3,192),(2,288),(1,528)]),.base (.forbidden [(1,24),(3,36),(0,129),(2,258)]),.base (.forbidden [(2,24),(3,36),(0,129),(1,258)]),.base (.forbidden [(3,24),(2,36),(0,129),(1,258)]),.base (.forbidden [(1,24),(2,36),(0,129),(3,320)]),.base (.forbidden [(1,24),(3,36),(0,129),(2,320)]),.base (.forbidden [(2,24),(3,36),(0,129),(1,320)])]
private theorem ok8816 : sourceBatch canon pool i pins db 8816 t8816=true := by decide +kernel
theorem src8824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8824 := sourceExtend h (src8816 h) ok8816
private def t8824 : Array Src := #[.base (.forbidden [(3,24),(1,36),(0,129),(2,320)]),.base (.forbidden [(3,24),(2,36),(0,129),(1,320)]),.base (.forbidden [(1,24),(3,36),(0,129),(2,514)]),.base (.forbidden [(1,24),(3,36),(0,129),(2,576)]),.base (.forbidden [(2,24),(1,36),(0,129),(3,576)]),.base (.forbidden [(2,24),(3,36),(0,129),(1,576)]),.base (.forbidden [(3,24),(1,36),(0,129),(2,576)]),.base (.forbidden [(3,24),(2,36),(0,129),(1,576)])]
private theorem ok8824 : sourceBatch canon pool i pins db 8824 t8824=true := by decide +kernel
theorem src8832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8832 := sourceExtend h (src8824 h) ok8824
end FiveSorted
