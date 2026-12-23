import FourOnePin20Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin20t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 3],.covering 5 [1, 3],.covering 6 [0, 1],.covering 6 [0, 2]]
private theorem FourOnePin20pass0 : chunk FourOnePin20.db FourOnePin20Pins 0 FourOnePin20t0 = true := by decide +kernel
theorem FourOnePin20Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin20pass0
private def FourOnePin20t18 : Array Tag := #[.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 24,.sameRow 0 20 48,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132]
private theorem FourOnePin20pass18 : chunk FourOnePin20.db FourOnePin20Pins 18 FourOnePin20t18 = true := by decide +kernel
theorem FourOnePin20Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 36 :=
  appendChunk h hs (FourOnePin20Prefix18 h hs) FourOnePin20pass18
private def FourOnePin20t36 : Array Tag := #[.sameRow 0 20 144,.sameRow 0 20 260,.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 73,.sameRow 0 24 80,.sameRow 0 24 144,.sameRow 0 24 272,.sameRow 0 34 514,.sameRow 0 37 40,.sameRow 0 37 68,.sameRow 0 37 73,.sameRow 0 37 96,.sameRow 0 37 129,.sameRow 0 37 132,.sameRow 0 37 160,.sameRow 0 37 257,.sameRow 0 37 260]
private theorem FourOnePin20pass36 : chunk FourOnePin20.db FourOnePin20Pins 36 FourOnePin20t36 = true := by decide +kernel
theorem FourOnePin20Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 54 :=
  appendChunk h hs (FourOnePin20Prefix36 h hs) FourOnePin20pass36
private def FourOnePin20t54 : Array Tag := #[.sameRow 0 40 48,.sameRow 0 40 73,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 288,.sameRow 0 66 514,.sameRow 0 68 73,.sameRow 0 68 80,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 68 320]
private theorem FourOnePin20pass54 : chunk FourOnePin20.db FourOnePin20Pins 54 FourOnePin20t54 = true := by decide +kernel
theorem FourOnePin20Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 72 :=
  appendChunk h hs (FourOnePin20Prefix54 h hs) FourOnePin20pass54
private def FourOnePin20t72 : Array Tag := #[.sameRow 0 73 96,.sameRow 0 73 129,.sameRow 0 73 136,.sameRow 0 73 192,.sameRow 0 73 320,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 132,.sameRow 0 129 136,.sameRow 0 129 144,.sameRow 0 129 160,.sameRow 0 129 257,.sameRow 0 129 384]
private theorem FourOnePin20pass72 : chunk FourOnePin20.db FourOnePin20Pins 72 FourOnePin20t72 = true := by decide +kernel
theorem FourOnePin20Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 90 :=
  appendChunk h hs (FourOnePin20Prefix72 h hs) FourOnePin20pass72
private def FourOnePin20t90 : Array Tag := #[.sameRow 0 130 514,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 384,.sameRow 0 257 264,.sameRow 0 257 320]
private theorem FourOnePin20pass90 : chunk FourOnePin20.db FourOnePin20Pins 90 FourOnePin20t90 = true := by decide +kernel
theorem FourOnePin20Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 108 :=
  appendChunk h hs (FourOnePin20Prefix90 h hs) FourOnePin20pass90
private def FourOnePin20t108 : Array Tag := #[.sameRow 0 257 384,.sameRow 0 258 514,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640]
private theorem FourOnePin20pass108 : chunk FourOnePin20.db FourOnePin20Pins 108 FourOnePin20t108 = true := by decide +kernel
theorem FourOnePin20Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 126 :=
  appendChunk h hs (FourOnePin20Prefix108 h hs) FourOnePin20pass108
private def FourOnePin20t126 : Array Tag := #[.sameRow 0 514 768,.sameRow 1 14 66,.sameRow 1 14 130,.sameRow 1 14 260,.sameRow 1 19 528,.sameRow 1 20 528,.sameRow 1 24 528,.sameRow 1 34 66,.sameRow 1 34 96,.sameRow 1 34 130,.sameRow 1 37 40,.sameRow 1 37 68,.sameRow 1 37 73,.sameRow 1 37 96,.sameRow 1 37 129,.sameRow 1 37 160,.sameRow 1 37 260,.sameRow 1 40 96]
private theorem FourOnePin20pass126 : chunk FourOnePin20.db FourOnePin20Pins 126 FourOnePin20t126 = true := by decide +kernel
theorem FourOnePin20Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 144 :=
  appendChunk h hs (FourOnePin20Prefix126 h hs) FourOnePin20pass126
private def FourOnePin20t144 : Array Tag := #[.sameRow 1 40 160,.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 528,.sameRow 1 66 68,.sameRow 1 66 130,.sameRow 1 66 258,.sameRow 1 66 320,.sameRow 1 68 96,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260,.sameRow 1 73 96,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320,.sameRow 1 80 528,.sameRow 1 96 160]
private theorem FourOnePin20pass144 : chunk FourOnePin20.db FourOnePin20Pins 144 FourOnePin20t144 = true := by decide +kernel
theorem FourOnePin20Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 162 :=
  appendChunk h hs (FourOnePin20Prefix144 h hs) FourOnePin20pass144
private def FourOnePin20t162 : Array Tag := #[.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 136,.sameRow 1 130 160,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 528,.sameRow 1 160 288,.sameRow 1 192 384,.sameRow 1 257 260]
private theorem FourOnePin20pass162 : chunk FourOnePin20.db FourOnePin20Pins 162 FourOnePin20t162 = true := by decide +kernel
theorem FourOnePin20Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 180 :=
  appendChunk h hs (FourOnePin20Prefix162 h hs) FourOnePin20pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
