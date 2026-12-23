import FourOnePin18G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin18t360 : Array Tag := #[.sameRow 3 24 136,.sameRow 3 24 144,.sameRow 3 34 48,.sameRow 3 34 66,.sameRow 3 34 130,.sameRow 3 37 40,.sameRow 3 37 48,.sameRow 3 37 68,.sameRow 3 37 73,.sameRow 3 37 96,.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 37 160,.sameRow 3 40 48,.sameRow 3 40 73,.sameRow 3 40 96,.sameRow 3 40 136,.sameRow 3 40 160]
private theorem FourOnePin18pass360 : chunk FourOnePin18.db FourOnePin18Pins 360 FourOnePin18t360 = true := by decide +kernel
theorem FourOnePin18Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 378 :=
  appendChunk h hs (FourOnePin18Prefix360 h hs) FourOnePin18pass360
private def FourOnePin18t378 : Array Tag := #[.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 48 144,.sameRow 3 48 160,.sameRow 3 66 130,.sameRow 3 66 192,.sameRow 3 68 80,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 73 80,.sameRow 3 73 96,.sameRow 3 73 129,.sameRow 3 73 136,.sameRow 3 73 192,.sameRow 3 80 96,.sameRow 3 80 144,.sameRow 3 80 192,.sameRow 3 96 160]
private theorem FourOnePin18pass378 : chunk FourOnePin18.db FourOnePin18Pins 378 FourOnePin18t378 = true := by decide +kernel
theorem FourOnePin18Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 396 :=
  appendChunk h hs (FourOnePin18Prefix378 h hs) FourOnePin18pass378
private def FourOnePin18t396 : Array Tag := #[.sameRow 3 96 192,.sameRow 3 129 130,.sameRow 3 129 132,.sameRow 3 129 136,.sameRow 3 129 144,.sameRow 3 129 160,.sameRow 3 129 192,.sameRow 3 130 132,.sameRow 3 130 136,.sameRow 3 130 144,.sameRow 3 130 160,.sameRow 3 130 192,.sameRow 3 132 136,.sameRow 3 132 144,.sameRow 3 132 192,.sameRow 3 136 144,.sameRow 3 136 160,.sameRow 3 136 192]
private theorem FourOnePin18pass396 : chunk FourOnePin18.db FourOnePin18Pins 396 FourOnePin18t396 = true := by decide +kernel
theorem FourOnePin18Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 414 :=
  appendChunk h hs (FourOnePin18Prefix396 h hs) FourOnePin18pass396
private def FourOnePin18t414 : Array Tag := #[.sameRow 3 144 160,.sameRow 3 144 192,.sameRow 3 160 192,.sameRow 3 257 768,.sameRow 3 258 768,.sameRow 3 260 768,.sameRow 3 264 768,.sameRow 3 272 768,.sameRow 3 288 768,.sameRow 3 320 768,.sameRow 3 384 768,.sameRow 3 513 768,.sameRow 3 520 768,.sameRow 3 528 768,.sameRow 3 544 768,.sameRow 3 576 768,.sameBlock 0 1 24,.sameBlock 0 1 40]
private theorem FourOnePin18pass414 : chunk FourOnePin18.db FourOnePin18Pins 414 FourOnePin18t414 = true := by decide +kernel
theorem FourOnePin18Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 432 :=
  appendChunk h hs (FourOnePin18Prefix414 h hs) FourOnePin18pass414
private def FourOnePin18t432 : Array Tag := #[.sameBlock 0 1 48,.sameBlock 0 1 73,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 129,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.twoTriples 0 1 37 19,.twoTriples 0 1 37 73]
private theorem FourOnePin18pass432 : chunk FourOnePin18.db FourOnePin18Pins 432 FourOnePin18t432 = true := by decide +kernel
theorem FourOnePin18Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 450 :=
  appendChunk h hs (FourOnePin18Prefix432 h hs) FourOnePin18pass432
private def FourOnePin18t450 : Array Tag := #[.twoTriples 0 1 73 19,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 40,.sameBlock 0 2 48,.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 257,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 514,.twoTriples 0 2 37 14,.twoTriples 0 2 37 19,.twoTriples 0 2 37 73]
private theorem FourOnePin18pass450 : chunk FourOnePin18.db FourOnePin18Pins 450 FourOnePin18t450 = true := by decide +kernel
theorem FourOnePin18Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 468 :=
  appendChunk h hs (FourOnePin18Prefix450 h hs) FourOnePin18pass450
private def FourOnePin18t468 : Array Tag := #[.twoTriples 0 2 73 14,.twoTriples 0 2 73 19,.twoTriples 0 2 73 37,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 129,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 160,.sameBlock 0 3 192,.sameBlock 0 3 514,.twoTriples 0 3 37 14]
private theorem FourOnePin18pass468 : chunk FourOnePin18.db FourOnePin18Pins 468 FourOnePin18t468 = true := by decide +kernel
theorem FourOnePin18Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 486 :=
  appendChunk h hs (FourOnePin18Prefix468 h hs) FourOnePin18pass468
private def FourOnePin18t486 : Array Tag := #[.twoTriples 0 3 37 19,.twoTriples 0 3 37 73,.twoTriples 0 3 73 14,.twoTriples 0 3 73 19,.twoTriples 0 3 73 37,.sameBlock 1 2 19,.sameBlock 1 2 24,.sameBlock 1 2 34,.sameBlock 1 2 40,.sameBlock 1 2 48,.sameBlock 1 2 66,.sameBlock 1 2 80,.sameBlock 1 2 96,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 288]
private theorem FourOnePin18pass486 : chunk FourOnePin18.db FourOnePin18Pins 486 FourOnePin18t486 = true := by decide +kernel
theorem FourOnePin18Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 504 :=
  appendChunk h hs (FourOnePin18Prefix486 h hs) FourOnePin18pass486
private def FourOnePin18t504 : Array Tag := #[.sameBlock 1 2 320,.sameBlock 1 2 516,.twoTriples 1 2 19 14,.twoTriples 1 2 19 37,.twoTriples 1 2 19 73,.twoTriples 1 2 73 14,.twoTriples 1 2 73 19,.twoTriples 1 2 73 37,.sameBlock 1 3 19,.sameBlock 1 3 24,.sameBlock 1 3 34,.sameBlock 1 3 40,.sameBlock 1 3 48,.sameBlock 1 3 66,.sameBlock 1 3 80,.sameBlock 1 3 96,.sameBlock 1 3 129,.sameBlock 1 3 130]
private theorem FourOnePin18pass504 : chunk FourOnePin18.db FourOnePin18Pins 504 FourOnePin18t504 = true := by decide +kernel
theorem FourOnePin18Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 522 :=
  appendChunk h hs (FourOnePin18Prefix504 h hs) FourOnePin18pass504
private def FourOnePin18t522 : Array Tag := #[.sameBlock 1 3 136,.sameBlock 1 3 144,.sameBlock 1 3 160,.sameBlock 1 3 192,.sameBlock 1 3 516,.twoTriples 1 3 19 14,.twoTriples 1 3 19 37,.twoTriples 1 3 19 73,.twoTriples 1 3 73 14,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37,.sameBlock 2 3 20,.sameBlock 2 3 24,.sameBlock 2 3 34,.sameBlock 2 3 40,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 73]
private theorem FourOnePin18pass522 : chunk FourOnePin18.db FourOnePin18Pins 522 FourOnePin18t522 = true := by decide +kernel
theorem FourOnePin18Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 540 :=
  appendChunk h hs (FourOnePin18Prefix522 h hs) FourOnePin18pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
