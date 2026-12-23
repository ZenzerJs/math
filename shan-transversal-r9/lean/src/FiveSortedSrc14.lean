import FiveSortedSrc13

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t896 : Array Src := #[.base (.sameRow 3 264 272),.base (.sameRow 3 264 288),.base (.sameRow 3 264 320),.base (.sameRow 3 264 384),.base (.sameRow 3 264 520),.base (.sameRow 3 264 768),.base (.sameRow 3 272 288),.base (.sameRow 3 272 320)]
private theorem ok896 : sourceBatch canon pool i pins db 896 t896=true := by decide +kernel
theorem src904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 904 := sourceExtend h (src896 h) ok896
private def t904 : Array Src := #[.base (.sameRow 3 272 384),.base (.sameRow 3 272 528),.base (.sameRow 3 272 768),.base (.sameRow 3 288 320),.base (.sameRow 3 288 384),.base (.sameRow 3 288 544),.base (.sameRow 3 288 768),.base (.sameRow 3 320 384)]
private theorem ok904 : sourceBatch canon pool i pins db 904 t904=true := by decide +kernel
theorem src912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 912 := sourceExtend h (src904 h) ok904
private def t912 : Array Src := #[.base (.sameRow 3 320 576),.base (.sameRow 3 320 768),.base (.sameRow 3 384 640),.base (.sameRow 3 384 768),.base (.sameRow 3 513 514),.base (.sameRow 3 513 516),.base (.sameRow 3 513 520),.base (.sameRow 3 513 528)]
private theorem ok912 : sourceBatch canon pool i pins db 912 t912=true := by decide +kernel
theorem src920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 920 := sourceExtend h (src912 h) ok912
private def t920 : Array Src := #[.base (.sameRow 3 513 544),.base (.sameRow 3 513 576),.base (.sameRow 3 513 640),.base (.sameRow 3 513 768),.base (.sameRow 3 514 516),.base (.sameRow 3 514 520),.base (.sameRow 3 514 528),.base (.sameRow 3 514 544)]
private theorem ok920 : sourceBatch canon pool i pins db 920 t920=true := by decide +kernel
theorem src928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 928 := sourceExtend h (src920 h) ok920
private def t928 : Array Src := #[.base (.sameRow 3 514 576),.base (.sameRow 3 514 640),.base (.sameRow 3 514 768),.base (.sameRow 3 516 520),.base (.sameRow 3 516 528),.base (.sameRow 3 516 544),.base (.sameRow 3 516 576),.base (.sameRow 3 516 640)]
private theorem ok928 : sourceBatch canon pool i pins db 928 t928=true := by decide +kernel
theorem src936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 936 := sourceExtend h (src928 h) ok928
private def t936 : Array Src := #[.base (.sameRow 3 516 768),.base (.sameRow 3 520 528),.base (.sameRow 3 520 544),.base (.sameRow 3 520 576),.base (.sameRow 3 520 640),.base (.sameRow 3 520 768),.base (.sameRow 3 528 544),.base (.sameRow 3 528 576)]
private theorem ok936 : sourceBatch canon pool i pins db 936 t936=true := by decide +kernel
theorem src944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 944 := sourceExtend h (src936 h) ok936
private def t944 : Array Src := #[.base (.sameRow 3 528 640),.base (.sameRow 3 528 768),.base (.sameRow 3 544 576),.base (.sameRow 3 544 640),.base (.sameRow 3 544 768),.base (.sameRow 3 576 640),.base (.sameRow 3 576 768),.base (.sameRow 3 640 768)]
private theorem ok944 : sourceBatch canon pool i pins db 944 t944=true := by decide +kernel
theorem src952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 952 := sourceExtend h (src944 h) ok944
private def t952 : Array Src := #[.base (.sameBlock 0 1 13),.base (.sameBlock 0 1 22),.base (.sameBlock 0 1 24),.base (.sameBlock 0 1 36),.base (.sameBlock 0 1 49),.base (.sameBlock 0 1 67),.base (.sameBlock 0 1 68),.base (.sameBlock 0 1 72)]
private theorem ok952 : sourceBatch canon pool i pins db 952 t952=true := by decide +kernel
theorem src960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 960 := sourceExtend h (src952 h) ok952
end FiveSorted
