import FourOnePin23Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin23t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 2],.covering 5 [0, 3]]
private theorem FourOnePin23pass0 : chunk FourOnePin23.db FourOnePin23Pins 0 FourOnePin23t0 = true := by decide +kernel
theorem FourOnePin23Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin23pass0
private def FourOnePin23t18 : Array Tag := #[.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 37,.sameRow 0 20 48,.sameRow 0 20 68]
private theorem FourOnePin23pass18 : chunk FourOnePin23.db FourOnePin23Pins 18 FourOnePin23t18 = true := by decide +kernel
theorem FourOnePin23Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 36 :=
  appendChunk h hs (FourOnePin23Prefix18 h hs) FourOnePin23pass18
private def FourOnePin23t36 : Array Tag := #[.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 144,.sameRow 0 20 260,.sameRow 0 20 272,.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 73,.sameRow 0 24 80,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 514,.sameRow 0 37 73,.sameRow 0 37 96,.sameRow 0 37 129,.sameRow 0 37 132]
private theorem FourOnePin23pass36 : chunk FourOnePin23.db FourOnePin23Pins 36 FourOnePin23t36 = true := by decide +kernel
theorem FourOnePin23Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 54 :=
  appendChunk h hs (FourOnePin23Prefix36 h hs) FourOnePin23pass36
private def FourOnePin23t54 : Array Tag := #[.sameRow 0 37 260,.sameRow 0 37 288,.sameRow 0 40 48,.sameRow 0 40 73,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 264,.sameRow 0 48 80,.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 514,.sameRow 0 68 80,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 68 320]
private theorem FourOnePin23pass54 : chunk FourOnePin23.db FourOnePin23Pins 54 FourOnePin23t54 = true := by decide +kernel
theorem FourOnePin23Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 72 :=
  appendChunk h hs (FourOnePin23Prefix54 h hs) FourOnePin23pass54
private def FourOnePin23t72 : Array Tag := #[.sameRow 0 73 80,.sameRow 0 73 96,.sameRow 0 73 129,.sameRow 0 73 136,.sameRow 0 73 192,.sameRow 0 73 257,.sameRow 0 73 264,.sameRow 0 73 320,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 132,.sameRow 0 129 136,.sameRow 0 129 144]
private theorem FourOnePin23pass72 : chunk FourOnePin23.db FourOnePin23Pins 72 FourOnePin23t72 = true := by decide +kernel
theorem FourOnePin23Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 90 :=
  appendChunk h hs (FourOnePin23Prefix72 h hs) FourOnePin23pass72
private def FourOnePin23t90 : Array Tag := #[.sameRow 0 129 160,.sameRow 0 129 192,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 514,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 192]
private theorem FourOnePin23pass90 : chunk FourOnePin23.db FourOnePin23Pins 90 FourOnePin23t90 = true := by decide +kernel
theorem FourOnePin23Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 108 :=
  appendChunk h hs (FourOnePin23Prefix90 h hs) FourOnePin23pass90
private def FourOnePin23t108 : Array Tag := #[.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 260,.sameRow 0 257 264,.sameRow 0 257 272,.sameRow 0 257 288,.sameRow 0 258 514,.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288]
private theorem FourOnePin23pass108 : chunk FourOnePin23.db FourOnePin23Pins 108 FourOnePin23t108 = true := by decide +kernel
theorem FourOnePin23Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 126 :=
  appendChunk h hs (FourOnePin23Prefix108 h hs) FourOnePin23pass108
private def FourOnePin23t126 : Array Tag := #[.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640,.sameRow 0 514 768,.sameRow 1 14 20,.sameRow 1 14 24]
private theorem FourOnePin23pass126 : chunk FourOnePin23.db FourOnePin23Pins 126 FourOnePin23t126 = true := by decide +kernel
theorem FourOnePin23Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 144 :=
  appendChunk h hs (FourOnePin23Prefix126 h hs) FourOnePin23pass126
private def FourOnePin23t144 : Array Tag := #[.sameRow 1 14 66,.sameRow 1 14 68,.sameRow 1 14 73,.sameRow 1 14 130,.sameRow 1 14 136,.sameRow 1 14 258,.sameRow 1 14 260,.sameRow 1 14 264,.sameRow 1 19 20,.sameRow 1 19 24,.sameRow 1 19 66,.sameRow 1 19 80,.sameRow 1 19 129,.sameRow 1 19 130,.sameRow 1 19 257,.sameRow 1 19 258,.sameRow 1 20 24,.sameRow 1 20 68]
private theorem FourOnePin23pass144 : chunk FourOnePin23.db FourOnePin23Pins 144 FourOnePin23t144 = true := by decide +kernel
theorem FourOnePin23Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 162 :=
  appendChunk h hs (FourOnePin23Prefix144 h hs) FourOnePin23pass144
private def FourOnePin23t162 : Array Tag := #[.sameRow 1 20 80,.sameRow 1 20 132,.sameRow 1 20 144,.sameRow 1 20 260,.sameRow 1 20 272,.sameRow 1 24 73,.sameRow 1 24 80,.sameRow 1 24 136,.sameRow 1 24 144,.sameRow 1 24 264,.sameRow 1 24 272,.sameRow 1 34 544,.sameRow 1 37 544,.sameRow 1 40 544,.sameRow 1 48 544,.sameRow 1 66 80,.sameRow 1 66 192,.sameRow 1 66 258]
private theorem FourOnePin23pass162 : chunk FourOnePin23.db FourOnePin23Pins 162 FourOnePin23t162 = true := by decide +kernel
theorem FourOnePin23Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 180 :=
  appendChunk h hs (FourOnePin23Prefix162 h hs) FourOnePin23pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
