import FourOnePin04Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin04t0 : Array Tag := #[.covering 1 [0, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 3],.covering 4 [1, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [1, 2],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3]]
private theorem FourOnePin04pass0 : chunk FourOnePin04.db FourOnePin04Pins 0 FourOnePin04t0 = true := by decide +kernel
theorem FourOnePin04Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin04pass0
private def FourOnePin04t18 : Array Tag := #[.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 20,.sameRow 0 14 40,.sameRow 0 14 130,.sameRow 0 19 513,.sameRow 0 20 48,.sameRow 0 20 68,.sameRow 0 20 80]
private theorem FourOnePin04pass18 : chunk FourOnePin04.db FourOnePin04Pins 18 FourOnePin04t18 = true := by decide +kernel
theorem FourOnePin04Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 36 :=
  appendChunk h hs (FourOnePin04Prefix18 h hs) FourOnePin04pass18
private def FourOnePin04t36 : Array Tag := #[.sameRow 0 20 132,.sameRow 0 20 260,.sameRow 0 24 40,.sameRow 0 24 80,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 130,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 96]
private theorem FourOnePin04pass36 : chunk FourOnePin04.db FourOnePin04Pins 36 FourOnePin04t36 = true := by decide +kernel
theorem FourOnePin04Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 54 :=
  appendChunk h hs (FourOnePin04Prefix36 h hs) FourOnePin04pass36
private def FourOnePin04t54 : Array Tag := #[.sameRow 0 48 160,.sameRow 0 48 288,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 66 320,.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 73 513,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 129 513,.sameRow 0 130 258,.sameRow 0 132 136]
private theorem FourOnePin04pass54 : chunk FourOnePin04.db FourOnePin04Pins 54 FourOnePin04t54 = true := by decide +kernel
theorem FourOnePin04Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 72 :=
  appendChunk h hs (FourOnePin04Prefix54 h hs) FourOnePin04pass54
private def FourOnePin04t72 : Array Tag := #[.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513]
private theorem FourOnePin04pass72 : chunk FourOnePin04.db FourOnePin04Pins 72 FourOnePin04t72 = true := by decide +kernel
theorem FourOnePin04Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 90 :=
  appendChunk h hs (FourOnePin04Prefix72 h hs) FourOnePin04pass72
private def FourOnePin04t90 : Array Tag := #[.sameRow 0 258 264,.sameRow 0 258 320,.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516]
private theorem FourOnePin04pass90 : chunk FourOnePin04.db FourOnePin04Pins 90 FourOnePin04t90 = true := by decide +kernel
theorem FourOnePin04Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 108 :=
  appendChunk h hs (FourOnePin04Prefix90 h hs) FourOnePin04pass90
private def FourOnePin04t108 : Array Tag := #[.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 514,.sameRow 1 19 514,.sameRow 1 20 24,.sameRow 1 20 68,.sameRow 1 20 132,.sameRow 1 20 272,.sameRow 1 24 264,.sameRow 1 34 514,.sameRow 1 37 96,.sameRow 1 37 160,.sameRow 1 37 257,.sameRow 1 37 260]
private theorem FourOnePin04pass108 : chunk FourOnePin04.db FourOnePin04Pins 108 FourOnePin04t108 = true := by decide +kernel
theorem FourOnePin04Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 126 :=
  appendChunk h hs (FourOnePin04Prefix108 h hs) FourOnePin04pass108
private def FourOnePin04t126 : Array Tag := #[.sameRow 1 37 288,.sameRow 1 40 96,.sameRow 1 40 136,.sameRow 1 40 264,.sameRow 1 48 96,.sameRow 1 48 288,.sameRow 1 66 514,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 80 144,.sameRow 1 80 320,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 257]
private theorem FourOnePin04pass126 : chunk FourOnePin04.db FourOnePin04Pins 126 FourOnePin04t126 = true := by decide +kernel
theorem FourOnePin04Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 144 :=
  appendChunk h hs (FourOnePin04Prefix126 h hs) FourOnePin04pass126
private def FourOnePin04t144 : Array Tag := #[.sameRow 1 130 514,.sameRow 1 132 136,.sameRow 1 132 160,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 384,.sameRow 1 257 288,.sameRow 1 258 514,.sameRow 1 260 264,.sameRow 1 260 288]
private theorem FourOnePin04pass144 : chunk FourOnePin04.db FourOnePin04Pins 144 FourOnePin04t144 = true := by decide +kernel
theorem FourOnePin04Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 162 :=
  appendChunk h hs (FourOnePin04Prefix144 h hs) FourOnePin04pass144
private def FourOnePin04t162 : Array Tag := #[.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 384,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 14 130,.sameRow 2 14 258]
private theorem FourOnePin04pass162 : chunk FourOnePin04.db FourOnePin04Pins 162 FourOnePin04t162 = true := by decide +kernel
theorem FourOnePin04Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 180 :=
  appendChunk h hs (FourOnePin04Prefix162 h hs) FourOnePin04pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
