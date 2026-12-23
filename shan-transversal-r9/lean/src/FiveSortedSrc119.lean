import FiveSortedSrc118

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7616 : Array Src := #[.base (.forbidden [(1,136),(0,288),(2,528)]),.base (.forbidden [(1,136),(0,288),(3,528)]),.base (.forbidden [(1,136),(2,288),(0,528)]),.base (.forbidden [(1,136),(2,288),(3,528)]),.base (.forbidden [(1,136),(3,288),(0,528)]),.base (.forbidden [(1,136),(3,288),(2,528)]),.base (.forbidden [(2,136),(0,288),(1,528)]),.base (.forbidden [(2,136),(0,288),(3,528)])]
private theorem ok7616 : sourceBatch canon pool i pins db 7616 t7616=true := by decide +kernel
theorem src7624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7624 := sourceExtend h (src7616 h) ok7616
private def t7624 : Array Src := #[.base (.forbidden [(2,136),(1,288),(0,528)]),.base (.forbidden [(2,136),(1,288),(3,528)]),.base (.forbidden [(2,136),(3,288),(0,528)]),.base (.forbidden [(2,136),(3,288),(1,528)]),.base (.forbidden [(3,136),(1,288),(2,528)]),.base (.forbidden [(3,136),(2,288),(1,528)]),.base (.forbidden [(0,136),(1,288),(2,576)]),.base (.forbidden [(0,136),(1,288),(3,576)])]
private theorem ok7624 : sourceBatch canon pool i pins db 7624 t7624=true := by decide +kernel
theorem src7632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7632 := sourceExtend h (src7624 h) ok7624
private def t7632 : Array Src := #[.base (.forbidden [(0,136),(2,288),(1,576)]),.base (.forbidden [(0,136),(2,288),(3,576)]),.base (.forbidden [(0,136),(3,288),(1,576)]),.base (.forbidden [(0,136),(3,288),(2,576)]),.base (.forbidden [(1,136),(0,288),(2,576)]),.base (.forbidden [(1,136),(0,288),(3,576)]),.base (.forbidden [(1,136),(2,288),(0,576)]),.base (.forbidden [(1,136),(2,288),(3,576)])]
private theorem ok7632 : sourceBatch canon pool i pins db 7632 t7632=true := by decide +kernel
theorem src7640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7640 := sourceExtend h (src7632 h) ok7632
private def t7640 : Array Src := #[.base (.forbidden [(1,136),(3,288),(0,576)]),.base (.forbidden [(1,136),(3,288),(2,576)]),.base (.forbidden [(2,136),(0,288),(1,576)]),.base (.forbidden [(2,136),(0,288),(3,576)]),.base (.forbidden [(2,136),(1,288),(0,576)]),.base (.forbidden [(2,136),(1,288),(3,576)]),.base (.forbidden [(2,136),(3,288),(0,576)]),.base (.forbidden [(2,136),(3,288),(1,576)])]
private theorem ok7640 : sourceBatch canon pool i pins db 7640 t7640=true := by decide +kernel
theorem src7648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7648 := sourceExtend h (src7640 h) ok7640
private def t7648 : Array Src := #[.base (.forbidden [(3,136),(0,288),(1,576)]),.base (.forbidden [(3,136),(1,288),(0,576)]),.base (.forbidden [(3,136),(1,288),(2,576)]),.base (.forbidden [(0,136),(1,320),(2,513)]),.base (.forbidden [(0,136),(1,320),(3,513)]),.base (.forbidden [(0,136),(2,320),(1,513)]),.base (.forbidden [(0,136),(3,320),(1,513)]),.base (.forbidden [(0,136),(3,320),(2,513)])]
private theorem ok7648 : sourceBatch canon pool i pins db 7648 t7648=true := by decide +kernel
theorem src7656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7656 := sourceExtend h (src7648 h) ok7648
private def t7656 : Array Src := #[.base (.forbidden [(1,136),(0,320),(2,513)]),.base (.forbidden [(1,136),(0,320),(3,513)]),.base (.forbidden [(1,136),(2,320),(0,513)]),.base (.forbidden [(1,136),(2,320),(3,513)]),.base (.forbidden [(1,136),(3,320),(0,513)]),.base (.forbidden [(1,136),(3,320),(2,513)]),.base (.forbidden [(2,136),(0,320),(1,513)]),.base (.forbidden [(2,136),(0,320),(3,513)])]
private theorem ok7656 : sourceBatch canon pool i pins db 7656 t7656=true := by decide +kernel
theorem src7664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7664 := sourceExtend h (src7656 h) ok7656
private def t7664 : Array Src := #[.base (.forbidden [(2,136),(1,320),(0,513)]),.base (.forbidden [(2,136),(1,320),(3,513)]),.base (.forbidden [(2,136),(3,320),(1,513)]),.base (.forbidden [(3,136),(0,320),(2,513)]),.base (.forbidden [(3,136),(1,320),(2,513)]),.base (.forbidden [(3,136),(2,320),(1,513)]),.base (.forbidden [(0,136),(1,320),(2,514)]),.base (.forbidden [(0,136),(1,320),(3,514)])]
private theorem ok7664 : sourceBatch canon pool i pins db 7664 t7664=true := by decide +kernel
theorem src7672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7672 := sourceExtend h (src7664 h) ok7664
private def t7672 : Array Src := #[.base (.forbidden [(0,136),(2,320),(1,514)]),.base (.forbidden [(0,136),(3,320),(1,514)]),.base (.forbidden [(0,136),(3,320),(2,514)]),.base (.forbidden [(1,136),(0,320),(2,514)]),.base (.forbidden [(1,136),(0,320),(3,514)]),.base (.forbidden [(1,136),(2,320),(0,514)]),.base (.forbidden [(1,136),(2,320),(3,514)]),.base (.forbidden [(1,136),(3,320),(0,514)])]
private theorem ok7672 : sourceBatch canon pool i pins db 7672 t7672=true := by decide +kernel
theorem src7680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7680 := sourceExtend h (src7672 h) ok7672
end FiveSorted
