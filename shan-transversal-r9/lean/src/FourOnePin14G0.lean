import FourOnePin14Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin14t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 3],.covering 4 [1, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [1, 2],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3]]
private theorem FourOnePin14pass0 : chunk FourOnePin14.db FourOnePin14Pins 0 FourOnePin14t0 = true := by decide +kernel
theorem FourOnePin14Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin14pass0
private def FourOnePin14t18 : Array Tag := #[.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 260,.sameRow 0 24 48,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264]
private theorem FourOnePin14pass18 : chunk FourOnePin14.db FourOnePin14Pins 18 FourOnePin14t18 = true := by decide +kernel
theorem FourOnePin14Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 36 :=
  appendChunk h hs (FourOnePin14Prefix18 h hs) FourOnePin14pass18
private def FourOnePin14t36 : Array Tag := #[.sameRow 0 24 272,.sameRow 0 34 514,.sameRow 0 37 68,.sameRow 0 37 73,.sameRow 0 37 132,.sameRow 0 37 257,.sameRow 0 37 260,.sameRow 0 40 73,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 48 80,.sameRow 0 48 144,.sameRow 0 48 272,.sameRow 0 66 514,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 73 96,.sameRow 0 73 129]
private theorem FourOnePin14pass36 : chunk FourOnePin14.db FourOnePin14Pins 36 FourOnePin14t36 = true := by decide +kernel
theorem FourOnePin14Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 54 :=
  appendChunk h hs (FourOnePin14Prefix36 h hs) FourOnePin14pass36
private def FourOnePin14t54 : Array Tag := #[.sameRow 0 73 136,.sameRow 0 73 192,.sameRow 0 73 257,.sameRow 0 73 264,.sameRow 0 73 320,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 192,.sameRow 0 96 320,.sameRow 0 129 136,.sameRow 0 129 192,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 514,.sameRow 0 132 260]
private theorem FourOnePin14pass54 : chunk FourOnePin14.db FourOnePin14Pins 54 FourOnePin14t54 = true := by decide +kernel
theorem FourOnePin14Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 72 :=
  appendChunk h hs (FourOnePin14Prefix54 h hs) FourOnePin14pass54
private def FourOnePin14t72 : Array Tag := #[.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 260,.sameRow 0 257 264,.sameRow 0 257 272,.sameRow 0 257 320,.sameRow 0 257 384,.sameRow 0 258 514]
private theorem FourOnePin14pass72 : chunk FourOnePin14.db FourOnePin14Pins 72 FourOnePin14t72 = true := by decide +kernel
theorem FourOnePin14Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 90 :=
  appendChunk h hs (FourOnePin14Prefix72 h hs) FourOnePin14pass72
private def FourOnePin14t90 : Array Tag := #[.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640,.sameRow 0 514 768,.sameRow 1 14 516,.sameRow 1 19 34,.sameRow 1 19 66]
private theorem FourOnePin14pass90 : chunk FourOnePin14.db FourOnePin14Pins 90 FourOnePin14t90 = true := by decide +kernel
theorem FourOnePin14Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 108 :=
  appendChunk h hs (FourOnePin14Prefix90 h hs) FourOnePin14pass90
private def FourOnePin14t108 : Array Tag := #[.sameRow 1 19 73,.sameRow 1 19 129,.sameRow 1 19 130,.sameRow 1 19 257,.sameRow 1 19 258,.sameRow 1 20 516,.sameRow 1 24 40,.sameRow 1 24 48,.sameRow 1 24 73,.sameRow 1 24 80,.sameRow 1 24 136,.sameRow 1 24 264,.sameRow 1 34 40,.sameRow 1 34 66,.sameRow 1 37 516,.sameRow 1 40 48,.sameRow 1 40 136,.sameRow 1 40 160]
private theorem FourOnePin14pass108 : chunk FourOnePin14.db FourOnePin14Pins 108 FourOnePin14t108 = true := by decide +kernel
theorem FourOnePin14Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 126 :=
  appendChunk h hs (FourOnePin14Prefix108 h hs) FourOnePin14pass108
private def FourOnePin14t126 : Array Tag := #[.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 96,.sameRow 1 48 160,.sameRow 1 48 288,.sameRow 1 66 73,.sameRow 1 66 80,.sameRow 1 66 96,.sameRow 1 66 130,.sameRow 1 66 192,.sameRow 1 66 258,.sameRow 1 66 320,.sameRow 1 68 516,.sameRow 1 73 80,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 73 192,.sameRow 1 80 96]
private theorem FourOnePin14pass126 : chunk FourOnePin14.db FourOnePin14Pins 126 FourOnePin14t126 = true := by decide +kernel
theorem FourOnePin14Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 144 :=
  appendChunk h hs (FourOnePin14Prefix126 h hs) FourOnePin14pass126
private def FourOnePin14t144 : Array Tag := #[.sameRow 1 80 192,.sameRow 1 80 320,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 136,.sameRow 1 129 144,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 136,.sameRow 1 130 144,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 516,.sameRow 1 136 144]
private theorem FourOnePin14pass144 : chunk FourOnePin14.db FourOnePin14Pins 144 FourOnePin14t144 = true := by decide +kernel
theorem FourOnePin14Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 162 :=
  appendChunk h hs (FourOnePin14Prefix144 h hs) FourOnePin14pass144
private def FourOnePin14t162 : Array Tag := #[.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 257 320,.sameRow 1 257 384,.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 516,.sameRow 1 264 272,.sameRow 1 264 288,.sameRow 1 264 384,.sameRow 1 272 320]
private theorem FourOnePin14pass162 : chunk FourOnePin14.db FourOnePin14Pins 162 FourOnePin14t162 = true := by decide +kernel
theorem FourOnePin14Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 180 :=
  appendChunk h hs (FourOnePin14Prefix162 h hs) FourOnePin14pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
