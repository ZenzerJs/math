import FourOnePin12Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin12t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [1, 2],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3]]
private theorem FourOnePin12pass0 : chunk FourOnePin12.db FourOnePin12Pins 0 FourOnePin12t0 = true := by decide +kernel
theorem FourOnePin12Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin12pass0
private def FourOnePin12t18 : Array Tag := #[.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 80,.sameRow 0 34 514,.sameRow 0 37 68,.sameRow 0 37 73,.sameRow 0 37 129,.sameRow 0 37 132,.sameRow 0 37 160,.sameRow 0 37 257]
private theorem FourOnePin12pass18 : chunk FourOnePin12.db FourOnePin12Pins 18 FourOnePin12t18 = true := by decide +kernel
theorem FourOnePin12Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 36 :=
  appendChunk h hs (FourOnePin12Prefix18 h hs) FourOnePin12pass18
private def FourOnePin12t36 : Array Tag := #[.sameRow 0 37 260,.sameRow 0 40 136,.sameRow 0 48 144,.sameRow 0 66 514,.sameRow 0 68 132,.sameRow 0 73 129,.sameRow 0 73 136,.sameRow 0 73 257,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 320,.sameRow 0 129 192,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 514,.sameRow 0 132 260]
private theorem FourOnePin12pass36 : chunk FourOnePin12.db FourOnePin12Pins 36 FourOnePin12t36 = true := by decide +kernel
theorem FourOnePin12Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 54 :=
  appendChunk h hs (FourOnePin12Prefix36 h hs) FourOnePin12pass36
private def FourOnePin12t54 : Array Tag := #[.sameRow 0 132 384,.sameRow 0 136 264,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 257 384,.sameRow 0 258 514,.sameRow 0 260 384,.sameRow 0 272 384,.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640,.sameRow 0 514 768,.sameRow 1 14 516]
private theorem FourOnePin12pass54 : chunk FourOnePin12.db FourOnePin12Pins 54 FourOnePin12t54 = true := by decide +kernel
theorem FourOnePin12Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 72 :=
  appendChunk h hs (FourOnePin12Prefix54 h hs) FourOnePin12pass54
private def FourOnePin12t72 : Array Tag := #[.sameRow 1 19 80,.sameRow 1 20 516,.sameRow 1 24 136,.sameRow 1 34 66,.sameRow 1 34 130,.sameRow 1 34 258,.sameRow 1 34 288,.sameRow 1 37 516,.sameRow 1 40 136,.sameRow 1 40 264,.sameRow 1 48 160,.sameRow 1 48 272,.sameRow 1 66 80,.sameRow 1 66 96,.sameRow 1 66 130,.sameRow 1 66 258,.sameRow 1 68 516,.sameRow 1 73 129]
private theorem FourOnePin12pass72 : chunk FourOnePin12.db FourOnePin12Pins 72 FourOnePin12t72 = true := by decide +kernel
theorem FourOnePin12Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 90 :=
  appendChunk h hs (FourOnePin12Prefix72 h hs) FourOnePin12pass72
private def FourOnePin12t90 : Array Tag := #[.sameRow 1 73 136,.sameRow 1 80 272,.sameRow 1 96 320,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 136,.sameRow 1 130 144,.sameRow 1 130 192,.sameRow 1 132 516,.sameRow 1 136 144,.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 160,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 192 384]
private theorem FourOnePin12pass90 : chunk FourOnePin12.db FourOnePin12Pins 90 FourOnePin12t90 = true := by decide +kernel
theorem FourOnePin12Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 108 :=
  appendChunk h hs (FourOnePin12Prefix90 h hs) FourOnePin12pass90
private def FourOnePin12t108 : Array Tag := #[.sameRow 1 260 516,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 513 516,.sameRow 1 516 528,.sameRow 1 516 544,.sameRow 1 516 576,.sameRow 1 516 640,.sameRow 1 516 768,.sameRow 2 14 520,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 20 260,.sameRow 2 24 520,.sameRow 2 34 66,.sameRow 2 34 130]
private theorem FourOnePin12pass108 : chunk FourOnePin12.db FourOnePin12Pins 108 FourOnePin12t108 = true := by decide +kernel
theorem FourOnePin12Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 126 :=
  appendChunk h hs (FourOnePin12Prefix108 h hs) FourOnePin12pass108
private def FourOnePin12t126 : Array Tag := #[.sameRow 2 34 160,.sameRow 2 34 258,.sameRow 2 37 68,.sameRow 2 37 129,.sameRow 2 37 132,.sameRow 2 37 257,.sameRow 2 37 260,.sameRow 2 40 520,.sameRow 2 48 96,.sameRow 2 48 272,.sameRow 2 48 288,.sameRow 2 68 80,.sameRow 2 68 132,.sameRow 2 68 260,.sameRow 2 73 520,.sameRow 2 80 144,.sameRow 2 80 272,.sameRow 2 96 320]
private theorem FourOnePin12pass126 : chunk FourOnePin12.db FourOnePin12Pins 126 FourOnePin12t126 = true := by decide +kernel
theorem FourOnePin12Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 144 :=
  appendChunk h hs (FourOnePin12Prefix126 h hs) FourOnePin12pass126
private def FourOnePin12t144 : Array Tag := #[.sameRow 2 130 160,.sameRow 2 130 258,.sameRow 2 132 160,.sameRow 2 132 260,.sameRow 2 136 520,.sameRow 2 144 160,.sameRow 2 144 384,.sameRow 2 160 384,.sameRow 2 192 384,.sameRow 2 257 258,.sameRow 2 257 260,.sameRow 2 257 288,.sameRow 2 260 288,.sameRow 2 260 320,.sameRow 2 260 384,.sameRow 2 264 520,.sameRow 2 272 288,.sameRow 2 272 384]
private theorem FourOnePin12pass144 : chunk FourOnePin12.db FourOnePin12Pins 144 FourOnePin12t144 = true := by decide +kernel
theorem FourOnePin12Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 162 :=
  appendChunk h hs (FourOnePin12Prefix144 h hs) FourOnePin12pass144
private def FourOnePin12t162 : Array Tag := #[.sameRow 2 288 320,.sameRow 2 288 384,.sameRow 2 320 384,.sameRow 2 513 520,.sameRow 2 520 528,.sameRow 2 520 544,.sameRow 2 520 576,.sameRow 2 520 640,.sameRow 2 520 768,.sameRow 3 14 130,.sameRow 3 19 528,.sameRow 3 20 528,.sameRow 3 34 130,.sameRow 3 34 258,.sameRow 3 37 68,.sameRow 3 37 129,.sameRow 3 37 257,.sameRow 3 37 288]
private theorem FourOnePin12pass162 : chunk FourOnePin12.db FourOnePin12Pins 162 FourOnePin12t162 = true := by decide +kernel
theorem FourOnePin12Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 180 :=
  appendChunk h hs (FourOnePin12Prefix162 h hs) FourOnePin12pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
