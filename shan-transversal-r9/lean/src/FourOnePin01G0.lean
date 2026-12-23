import FourOnePin01Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin01t0 : Array Tag := #[.covering 1 [0, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [1, 2],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2]]
private theorem FourOnePin01pass0 : chunk FourOnePin01.db FourOnePin01Pins 0 FourOnePin01t0 = true := by decide +kernel
theorem FourOnePin01Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin01pass0
private def FourOnePin01t18 : Array Tag := #[.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 132,.sameRow 0 19 513,.sameRow 0 20 132,.sameRow 0 24 80,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 34 66]
private theorem FourOnePin01pass18 : chunk FourOnePin01.db FourOnePin01Pins 18 FourOnePin01t18 = true := by decide +kernel
theorem FourOnePin01Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 36 :=
  appendChunk h hs (FourOnePin01Prefix18 h hs) FourOnePin01pass18
private def FourOnePin01t36 : Array Tag := #[.sameRow 0 34 130,.sameRow 0 34 258,.sameRow 0 34 288,.sameRow 0 37 513,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 73 513]
private theorem FourOnePin01pass36 : chunk FourOnePin01.db FourOnePin01Pins 36 FourOnePin01t36 = true := by decide +kernel
theorem FourOnePin01Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 54 :=
  appendChunk h hs (FourOnePin01Prefix36 h hs) FourOnePin01pass36
private def FourOnePin01t54 : Array Tag := #[.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 132,.sameRow 0 130 144,.sameRow 0 130 192,.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144]
private theorem FourOnePin01pass54 : chunk FourOnePin01.db FourOnePin01Pins 54 FourOnePin01t54 = true := by decide +kernel
theorem FourOnePin01Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 72 :=
  appendChunk h hs (FourOnePin01Prefix54 h hs) FourOnePin01pass54
private def FourOnePin01t72 : Array Tag := #[.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 288,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 264 288,.sameRow 0 264 384,.sameRow 0 272 288]
private theorem FourOnePin01pass72 : chunk FourOnePin01.db FourOnePin01Pins 72 FourOnePin01t72 = true := by decide +kernel
theorem FourOnePin01Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 90 :=
  appendChunk h hs (FourOnePin01Prefix72 h hs) FourOnePin01pass72
private def FourOnePin01t90 : Array Tag := #[.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 514,.sameRow 1 19 514,.sameRow 1 20 37,.sameRow 1 20 68,.sameRow 1 20 132,.sameRow 1 20 260,.sameRow 1 24 40]
private theorem FourOnePin01pass90 : chunk FourOnePin01.db FourOnePin01Pins 90 FourOnePin01t90 = true := by decide +kernel
theorem FourOnePin01Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 108 :=
  appendChunk h hs (FourOnePin01Prefix90 h hs) FourOnePin01pass90
private def FourOnePin01t108 : Array Tag := #[.sameRow 1 24 48,.sameRow 1 24 136,.sameRow 1 34 514,.sameRow 1 37 68,.sameRow 1 37 73,.sameRow 1 37 129,.sameRow 1 37 132,.sameRow 1 37 257,.sameRow 1 37 260,.sameRow 1 37 288,.sameRow 1 40 73,.sameRow 1 40 96,.sameRow 1 40 136,.sameRow 1 40 160,.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 80,.sameRow 1 48 144]
private theorem FourOnePin01pass108 : chunk FourOnePin01.db FourOnePin01Pins 108 FourOnePin01t108 = true := by decide +kernel
theorem FourOnePin01Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 126 :=
  appendChunk h hs (FourOnePin01Prefix108 h hs) FourOnePin01pass108
private def FourOnePin01t126 : Array Tag := #[.sameRow 1 48 160,.sameRow 1 48 272,.sameRow 1 66 514,.sameRow 1 68 132,.sameRow 1 68 260,.sameRow 1 73 96,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 73 264,.sameRow 1 80 96,.sameRow 1 80 144,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 320,.sameRow 1 129 257,.sameRow 1 130 514,.sameRow 1 132 160,.sameRow 1 132 260]
private theorem FourOnePin01pass126 : chunk FourOnePin01.db FourOnePin01Pins 126 FourOnePin01t126 = true := by decide +kernel
theorem FourOnePin01Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 144 :=
  appendChunk h hs (FourOnePin01Prefix126 h hs) FourOnePin01pass126
private def FourOnePin01t144 : Array Tag := #[.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 160,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 258 514,.sameRow 1 264 272,.sameRow 1 264 288,.sameRow 1 264 320,.sameRow 1 264 384]
private theorem FourOnePin01pass144 : chunk FourOnePin01.db FourOnePin01Pins 144 FourOnePin01t144 = true := by decide +kernel
theorem FourOnePin01Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 162 :=
  appendChunk h hs (FourOnePin01Prefix144 h hs) FourOnePin01pass144
private def FourOnePin01t162 : Array Tag := #[.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 320 384,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 14 516,.sameRow 2 19 258,.sameRow 2 20 516,.sameRow 2 24 48,.sameRow 2 24 80,.sameRow 2 24 136,.sameRow 2 34 66]
private theorem FourOnePin01pass162 : chunk FourOnePin01.db FourOnePin01Pins 162 FourOnePin01t162 = true := by decide +kernel
theorem FourOnePin01Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 180 :=
  appendChunk h hs (FourOnePin01Prefix162 h hs) FourOnePin01pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
