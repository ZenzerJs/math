import FourOnePin06Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin06t0 : Array Tag := #[.covering 1 [0, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [1, 3],.covering 6 [0, 1],.covering 6 [0, 2]]
private theorem FourOnePin06pass0 : chunk FourOnePin06.db FourOnePin06Pins 0 FourOnePin06t0 = true := by decide +kernel
theorem FourOnePin06Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin06pass0
private def FourOnePin06t18 : Array Tag := #[.covering 6 [1, 2],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 20,.sameRow 0 14 24,.sameRow 0 19 513,.sameRow 0 20 24,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 260,.sameRow 0 24 136]
private theorem FourOnePin06pass18 : chunk FourOnePin06.db FourOnePin06Pins 18 FourOnePin06t18 = true := by decide +kernel
theorem FourOnePin06Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 36 :=
  appendChunk h hs (FourOnePin06Prefix18 h hs) FourOnePin06pass18
private def FourOnePin06t36 : Array Tag := #[.sameRow 0 24 264,.sameRow 0 34 258,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 48 288,.sameRow 0 68 80,.sameRow 0 73 513,.sameRow 0 80 320,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 258,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 260]
private theorem FourOnePin06pass36 : chunk FourOnePin06.db FourOnePin06Pins 36 FourOnePin06t36 = true := by decide +kernel
theorem FourOnePin06Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 54 :=
  appendChunk h hs (FourOnePin06Prefix36 h hs) FourOnePin06pass36
private def FourOnePin06t54 : Array Tag := #[.sameRow 0 258 264,.sameRow 0 258 320,.sameRow 0 260 272,.sameRow 0 260 384,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 514,.sameRow 1 19 514,.sameRow 1 20 132]
private theorem FourOnePin06pass54 : chunk FourOnePin06.db FourOnePin06Pins 54 FourOnePin06t54 = true := by decide +kernel
theorem FourOnePin06Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 72 :=
  appendChunk h hs (FourOnePin06Prefix54 h hs) FourOnePin06pass54
private def FourOnePin06t72 : Array Tag := #[.sameRow 1 24 136,.sameRow 1 24 272,.sameRow 1 34 514,.sameRow 1 40 288,.sameRow 1 48 160,.sameRow 1 48 288,.sameRow 1 66 514,.sameRow 1 73 129,.sameRow 1 73 257,.sameRow 1 129 257,.sameRow 1 130 514,.sameRow 1 132 136,.sameRow 1 132 144,.sameRow 1 132 260,.sameRow 1 136 144,.sameRow 1 136 192,.sameRow 1 144 160,.sameRow 1 144 272]
private theorem FourOnePin06pass72 : chunk FourOnePin06.db FourOnePin06Pins 72 FourOnePin06t72 = true := by decide +kernel
theorem FourOnePin06Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 90 :=
  appendChunk h hs (FourOnePin06Prefix72 h hs) FourOnePin06pass72
private def FourOnePin06t90 : Array Tag := #[.sameRow 1 192 320,.sameRow 1 257 272,.sameRow 1 257 320,.sameRow 1 258 514,.sameRow 1 260 272,.sameRow 1 264 272,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 320 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 19 129,.sameRow 2 19 130]
private theorem FourOnePin06pass90 : chunk FourOnePin06.db FourOnePin06Pins 90 FourOnePin06t90 = true := by decide +kernel
theorem FourOnePin06Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 108 :=
  appendChunk h hs (FourOnePin06Prefix90 h hs) FourOnePin06pass90
private def FourOnePin06t108 : Array Tag := #[.sameRow 2 19 144,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 20 68,.sameRow 2 20 132,.sameRow 2 20 144,.sameRow 2 20 260,.sameRow 2 24 136,.sameRow 2 24 144,.sameRow 2 24 264,.sameRow 2 34 544,.sameRow 2 37 544,.sameRow 2 40 544,.sameRow 2 48 544,.sameRow 2 66 68,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 132]
private theorem FourOnePin06pass108 : chunk FourOnePin06.db FourOnePin06Pins 108 FourOnePin06t108 = true := by decide +kernel
theorem FourOnePin06Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 126 :=
  appendChunk h hs (FourOnePin06Prefix108 h hs) FourOnePin06pass108
private def FourOnePin06t126 : Array Tag := #[.sameRow 2 68 192,.sameRow 2 68 260,.sameRow 2 73 80,.sameRow 2 73 136,.sameRow 2 73 192,.sameRow 2 80 144,.sameRow 2 80 192,.sameRow 2 96 544,.sameRow 2 129 257,.sameRow 2 130 136,.sameRow 2 130 258,.sameRow 2 132 136,.sameRow 2 132 144,.sameRow 2 132 260,.sameRow 2 136 144,.sameRow 2 136 192,.sameRow 2 136 384,.sameRow 2 144 192]
private theorem FourOnePin06pass126 : chunk FourOnePin06.db FourOnePin06Pins 126 FourOnePin06t126 = true := by decide +kernel
theorem FourOnePin06Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 144 :=
  appendChunk h hs (FourOnePin06Prefix126 h hs) FourOnePin06pass126
private def FourOnePin06t144 : Array Tag := #[.sameRow 2 160 544,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 264 272,.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 384,.sameRow 2 288 544,.sameRow 2 516 544,.sameRow 2 520 544,.sameRow 2 528 544,.sameRow 2 544 576,.sameRow 2 544 640,.sameRow 2 544 768,.sameRow 3 19 48,.sameRow 3 19 129,.sameRow 3 19 130,.sameRow 3 19 144]
private theorem FourOnePin06pass144 : chunk FourOnePin06.db FourOnePin06Pins 144 FourOnePin06t144 = true := by decide +kernel
theorem FourOnePin06Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 162 :=
  appendChunk h hs (FourOnePin06Prefix144 h hs) FourOnePin06pass144
private def FourOnePin06t162 : Array Tag := #[.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 20 48,.sameRow 3 20 132,.sameRow 3 24 48,.sameRow 3 24 136,.sameRow 3 24 264,.sameRow 3 34 48,.sameRow 3 37 48,.sameRow 3 40 48,.sameRow 3 40 160,.sameRow 3 48 288,.sameRow 3 66 576,.sameRow 3 68 576,.sameRow 3 73 576,.sameRow 3 80 576,.sameRow 3 96 576,.sameRow 3 129 257]
private theorem FourOnePin06pass162 : chunk FourOnePin06.db FourOnePin06Pins 162 FourOnePin06t162 = true := by decide +kernel
theorem FourOnePin06Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 180 :=
  appendChunk h hs (FourOnePin06Prefix162 h hs) FourOnePin06pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
