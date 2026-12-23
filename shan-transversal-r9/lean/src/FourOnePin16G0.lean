import FourOnePin16Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin16t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 3],.covering 4 [1, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2]]
private theorem FourOnePin16pass0 : chunk FourOnePin16.db FourOnePin16Pins 0 FourOnePin16t0 = true := by decide +kernel
theorem FourOnePin16Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin16pass0
private def FourOnePin16t18 : Array Tag := #[.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 144,.sameRow 0 24 40]
private theorem FourOnePin16pass18 : chunk FourOnePin16.db FourOnePin16Pins 18 FourOnePin16t18 = true := by decide +kernel
theorem FourOnePin16Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 36 :=
  appendChunk h hs (FourOnePin16Prefix18 h hs) FourOnePin16pass18
private def FourOnePin16t36 : Array Tag := #[.sameRow 0 24 48,.sameRow 0 24 73,.sameRow 0 24 80,.sameRow 0 24 144,.sameRow 0 34 514,.sameRow 0 37 40,.sameRow 0 37 68,.sameRow 0 37 73,.sameRow 0 37 96,.sameRow 0 37 129,.sameRow 0 37 132,.sameRow 0 37 160,.sameRow 0 37 257,.sameRow 0 37 260,.sameRow 0 37 288,.sameRow 0 40 48,.sameRow 0 40 73,.sameRow 0 40 96]
private theorem FourOnePin16pass36 : chunk FourOnePin16.db FourOnePin16Pins 36 FourOnePin16t36 = true := by decide +kernel
theorem FourOnePin16Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 54 :=
  appendChunk h hs (FourOnePin16Prefix36 h hs) FourOnePin16pass36
private def FourOnePin16t54 : Array Tag := #[.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 514,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 73 80,.sameRow 0 73 96,.sameRow 0 73 129,.sameRow 0 73 136,.sameRow 0 73 192]
private theorem FourOnePin16pass54 : chunk FourOnePin16.db FourOnePin16Pins 54 FourOnePin16t54 = true := by decide +kernel
theorem FourOnePin16Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 72 :=
  appendChunk h hs (FourOnePin16Prefix54 h hs) FourOnePin16pass54
private def FourOnePin16t72 : Array Tag := #[.sameRow 0 73 264,.sameRow 0 73 320,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 136,.sameRow 0 129 144,.sameRow 0 129 160,.sameRow 0 129 257,.sameRow 0 130 514,.sameRow 0 132 136,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384]
private theorem FourOnePin16pass72 : chunk FourOnePin16.db FourOnePin16Pins 72 FourOnePin16t72 = true := by decide +kernel
theorem FourOnePin16Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 90 :=
  appendChunk h hs (FourOnePin16Prefix72 h hs) FourOnePin16pass72
private def FourOnePin16t90 : Array Tag := #[.sameRow 0 136 144,.sameRow 0 136 264,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 192 320,.sameRow 0 257 288,.sameRow 0 257 320,.sameRow 0 258 514,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 272 288,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384]
private theorem FourOnePin16pass90 : chunk FourOnePin16.db FourOnePin16Pins 90 FourOnePin16t90 = true := by decide +kernel
theorem FourOnePin16Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 108 :=
  appendChunk h hs (FourOnePin16Prefix90 h hs) FourOnePin16pass90
private def FourOnePin16t108 : Array Tag := #[.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640,.sameRow 0 514 768,.sameRow 1 14 516,.sameRow 1 19 24,.sameRow 1 19 34,.sameRow 1 19 48,.sameRow 1 19 66,.sameRow 1 19 73,.sameRow 1 19 80,.sameRow 1 19 129,.sameRow 1 19 130,.sameRow 1 19 144]
private theorem FourOnePin16pass108 : chunk FourOnePin16.db FourOnePin16Pins 108 FourOnePin16t108 = true := by decide +kernel
theorem FourOnePin16Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 126 :=
  appendChunk h hs (FourOnePin16Prefix108 h hs) FourOnePin16pass108
private def FourOnePin16t126 : Array Tag := #[.sameRow 1 19 257,.sameRow 1 19 258,.sameRow 1 19 272,.sameRow 1 20 516,.sameRow 1 24 40,.sameRow 1 24 48,.sameRow 1 24 73,.sameRow 1 24 80,.sameRow 1 24 136,.sameRow 1 34 40,.sameRow 1 34 66,.sameRow 1 34 130,.sameRow 1 34 160,.sameRow 1 34 258,.sameRow 1 34 288,.sameRow 1 37 516,.sameRow 1 40 48,.sameRow 1 40 73]
private theorem FourOnePin16pass126 : chunk FourOnePin16.db FourOnePin16Pins 126 FourOnePin16t126 = true := by decide +kernel
theorem FourOnePin16Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 144 :=
  appendChunk h hs (FourOnePin16Prefix126 h hs) FourOnePin16pass126
private def FourOnePin16t144 : Array Tag := #[.sameRow 1 40 96,.sameRow 1 40 136,.sameRow 1 40 160,.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 80,.sameRow 1 48 96,.sameRow 1 48 144,.sameRow 1 48 272,.sameRow 1 66 130,.sameRow 1 66 258,.sameRow 1 68 516,.sameRow 1 73 80,.sameRow 1 73 96,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 73 192,.sameRow 1 73 257]
private theorem FourOnePin16pass144 : chunk FourOnePin16.db FourOnePin16Pins 144 FourOnePin16t144 = true := by decide +kernel
theorem FourOnePin16Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 162 :=
  appendChunk h hs (FourOnePin16Prefix144 h hs) FourOnePin16pass144
private def FourOnePin16t162 : Array Tag := #[.sameRow 1 73 264,.sameRow 1 73 320,.sameRow 1 80 96,.sameRow 1 80 144,.sameRow 1 80 192,.sameRow 1 80 272,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 136,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 516,.sameRow 1 136 144,.sameRow 1 136 160,.sameRow 1 136 192]
private theorem FourOnePin16pass162 : chunk FourOnePin16.db FourOnePin16Pins 162 FourOnePin16t162 = true := by decide +kernel
theorem FourOnePin16Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 180 :=
  appendChunk h hs (FourOnePin16Prefix162 h hs) FourOnePin16pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
