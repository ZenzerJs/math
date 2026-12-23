import FourOnePin02Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin02t0 : Array Tag := #[.covering 1 [0, 2, 3],.covering 2 [0, 1, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3]]
private theorem FourOnePin02pass0 : chunk FourOnePin02.db FourOnePin02Pins 0 FourOnePin02t0 = true := by decide +kernel
theorem FourOnePin02Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin02pass0
private def FourOnePin02t18 : Array Tag := #[.covering 6 [1, 2],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 40,.sameRow 0 14 130,.sameRow 0 14 132,.sameRow 0 14 258,.sameRow 0 14 260,.sameRow 0 19 513,.sameRow 0 20 132,.sameRow 0 20 260,.sameRow 0 24 40]
private theorem FourOnePin02pass18 : chunk FourOnePin02.db FourOnePin02Pins 18 FourOnePin02t18 = true := by decide +kernel
theorem FourOnePin02Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 36 :=
  appendChunk h hs (FourOnePin02Prefix18 h hs) FourOnePin02pass18
private def FourOnePin02t36 : Array Tag := #[.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 130,.sameRow 0 34 258,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 48 144,.sameRow 0 48 288,.sameRow 0 68 80,.sameRow 0 73 513,.sameRow 0 80 96,.sameRow 0 80 192,.sameRow 0 80 320,.sameRow 0 96 192]
private theorem FourOnePin02pass36 : chunk FourOnePin02.db FourOnePin02Pins 36 FourOnePin02t36 = true := by decide +kernel
theorem FourOnePin02Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 54 :=
  appendChunk h hs (FourOnePin02Prefix36 h hs) FourOnePin02pass36
private def FourOnePin02t54 : Array Tag := #[.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 192 320,.sameRow 0 257 513,.sameRow 0 258 260]
private theorem FourOnePin02pass54 : chunk FourOnePin02.db FourOnePin02Pins 54 FourOnePin02t54 = true := by decide +kernel
theorem FourOnePin02Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 72 :=
  appendChunk h hs (FourOnePin02Prefix54 h hs) FourOnePin02pass54
private def FourOnePin02t72 : Array Tag := #[.sameRow 0 258 272,.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 288,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544]
private theorem FourOnePin02pass72 : chunk FourOnePin02.db FourOnePin02Pins 72 FourOnePin02t72 = true := by decide +kernel
theorem FourOnePin02Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 90 :=
  appendChunk h hs (FourOnePin02Prefix72 h hs) FourOnePin02pass72
private def FourOnePin02t90 : Array Tag := #[.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 514,.sameRow 1 19 514,.sameRow 1 20 68,.sameRow 1 20 132,.sameRow 1 20 260,.sameRow 1 24 48,.sameRow 1 24 136,.sameRow 1 24 144,.sameRow 1 34 514,.sameRow 1 37 73,.sameRow 1 37 129,.sameRow 1 37 132,.sameRow 1 37 257,.sameRow 1 37 260,.sameRow 1 37 288,.sameRow 1 40 48]
private theorem FourOnePin02pass90 : chunk FourOnePin02.db FourOnePin02Pins 90 FourOnePin02t90 = true := by decide +kernel
theorem FourOnePin02Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 108 :=
  appendChunk h hs (FourOnePin02Prefix90 h hs) FourOnePin02pass90
private def FourOnePin02t108 : Array Tag := #[.sameRow 1 40 73,.sameRow 1 40 136,.sameRow 1 40 288,.sameRow 1 48 80,.sameRow 1 48 96,.sameRow 1 48 144,.sameRow 1 48 160,.sameRow 1 48 272,.sameRow 1 48 288,.sameRow 1 66 514,.sameRow 1 68 132,.sameRow 1 68 260,.sameRow 1 73 96,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 73 320,.sameRow 1 80 96,.sameRow 1 80 320]
private theorem FourOnePin02pass108 : chunk FourOnePin02.db FourOnePin02Pins 108 FourOnePin02t108 = true := by decide +kernel
theorem FourOnePin02Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 126 :=
  appendChunk h hs (FourOnePin02Prefix108 h hs) FourOnePin02pass108
private def FourOnePin02t126 : Array Tag := #[.sameRow 1 96 192,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 514,.sameRow 1 132 136,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 144,.sameRow 1 136 160,.sameRow 1 136 384,.sameRow 1 144 160,.sameRow 1 144 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 258 514,.sameRow 1 260 288,.sameRow 1 264 288,.sameRow 1 264 384]
private theorem FourOnePin02pass126 : chunk FourOnePin02.db FourOnePin02Pins 126 FourOnePin02t126 = true := by decide +kernel
theorem FourOnePin02Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 144 :=
  appendChunk h hs (FourOnePin02Prefix126 h hs) FourOnePin02pass126
private def FourOnePin02t144 : Array Tag := #[.sameRow 1 272 384,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 14 516,.sameRow 2 19 129,.sameRow 2 19 130,.sameRow 2 19 257,.sameRow 2 19 272,.sameRow 2 20 516,.sameRow 2 24 40,.sameRow 2 24 48]
private theorem FourOnePin02pass144 : chunk FourOnePin02.db FourOnePin02Pins 144 FourOnePin02t144 = true := by decide +kernel
theorem FourOnePin02Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 162 :=
  appendChunk h hs (FourOnePin02Prefix144 h hs) FourOnePin02pass144
private def FourOnePin02t162 : Array Tag := #[.sameRow 2 24 136,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 66,.sameRow 2 34 130,.sameRow 2 34 160,.sameRow 2 34 258,.sameRow 2 37 516,.sameRow 2 40 48,.sameRow 2 40 136,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 144,.sameRow 2 48 160,.sameRow 2 48 272,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 516]
private theorem FourOnePin02pass162 : chunk FourOnePin02.db FourOnePin02Pins 162 FourOnePin02t162 = true := by decide +kernel
theorem FourOnePin02Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 180 :=
  appendChunk h hs (FourOnePin02Prefix162 h hs) FourOnePin02pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
