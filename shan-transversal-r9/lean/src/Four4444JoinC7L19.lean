import Four4444Unpack
import Four4444C3X5X9X48Actual
import Four4444C3X5X9X96Actual
import Four4444C3X5X24X96Actual
import Four4444C3X5X40X80Actual
import Four4444C3X9X20X33Actual
import Four4444C3X9X20X96Actual
import Four4444C3X9X36X80Actual
import Four4444R3X3X12X24Actual
import Four4444R3X3X12X48Actual
import Four4444R3X3X20X40Actual
import Four4444R3X3X24X40Actual
import Four4444R3X5X10X24Actual
import Four4444R3X5X10X40Actual
import Four4444R3X5X10X48Actual
import Four4444R3X5X18X40Actual
import Four4444R3X5X24X34Actual
import Four4444R3X5X24X40Actual
import Four4444R3X9X10X20Actual
import Four4444R3X9X12X18Actual
import Four4444R3X9X12X34Actual
import Four4444R3X9X12X48Actual
import Four4444R3X9X20X34Actual
import Four4444R3X12X17X34Actual
import Four4444R3X12X17X40Actual
import Four4444R3X12X18X33Actual
import Four4444R3X12X18X40Actual
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444.Progress
open LoFaroGeometry B50Common RainbowB49 B51Zero LooseTransport20 OML.Four4444
def doneCommon : List (List Nat) := [[3,5,9,48],[3,5,9,96],[3,5,24,96],[3,5,40,80],[3,9,20,33],[3,9,20,96],[3,9,36,80]]
def remainingCommon : List (List Nat) := []
theorem exhaustiveCommon : (doneCommon++remainingCommon).Perm Common.reps := by decide +kernel
theorem excludeCommon {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMask : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm Common.model)
    {row : List Nat} (hr : row∈doneCommon) (hw : (reorderedCodes H (clear H Q) a V).Perm row) : False := by
  simp only [doneCommon,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,9,48].Perm [9,48,3,5]))
    exact Four4444CommonCheck.C3X5X9X48.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,9,96].Perm [9,96,3,5]))
    exact Four4444CommonCheck.C3X5X9X96.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,24,96].Perm [5,24,96,3]))
    exact Four4444CommonCheck.C3X5X24X96.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,40,80].Perm [5,40,80,3]))
    exact Four4444CommonCheck.C3X5X40X80.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,20,33].Perm [33,20,3,9]))
    exact Four4444CommonCheck.C3X9X20X33.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,20,96].Perm [9,96,20,3]))
    exact Four4444CommonCheck.C3X9X20X96.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,36,80].Perm [9,36,80,3]))
    exact Four4444CommonCheck.C3X9X36X80.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
def doneLoose : List (List Nat) := [[3,3,12,24],[3,3,12,48],[3,3,20,40],[3,3,24,40],[3,5,10,24],[3,5,10,40],[3,5,10,48],[3,5,18,40],[3,5,24,34],[3,5,24,40],[3,9,10,20],[3,9,12,18],[3,9,12,34],[3,9,12,48],[3,9,20,34],[3,12,17,34],[3,12,17,40],[3,12,18,33],[3,12,18,40]]
def remainingLoose : List (List Nat) := []
theorem exhaustiveLoose : (doneLoose++remainingLoose).Perm Loose.reps := by decide +kernel
theorem excludeLoose {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMask : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm Loose.model)
    {row : List Nat} (hr : row∈doneLoose) (hw : (reorderedCodes H (clear H Q) a V).Perm row) : False := by
  simp only [doneLoose,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,3,12,24].Perm [3,24,12,3]))
    exact LooseTransport20.R3X3X12X24.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,3,12,48].Perm [3,48,12,3]))
    exact LooseTransport20.R3X3X12X48.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,3,20,40].Perm [3,20,40,3]))
    exact LooseTransport20.R3X3X20X40.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,3,24,40].Perm [3,24,40,3]))
    exact LooseTransport20.R3X3X24X40.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,10,24].Perm [10,5,24,3]))
    exact LooseTransport20.R3X5X10X24.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,10,40].Perm [10,5,40,3]))
    exact LooseTransport20.R3X5X10X40.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,10,48].Perm [10,48,5,3]))
    exact LooseTransport20.R3X5X10X48.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,18,40].Perm [3,5,40,18]))
    exact LooseTransport20.R3X5X18X40.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,24,34].Perm [3,5,24,34]))
    exact LooseTransport20.R3X5X24X34.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,5,24,40].Perm [3,5,24,40]))
    exact LooseTransport20.R3X5X24X40.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,10,20].Perm [10,20,3,9]))
    exact LooseTransport20.R3X9X10X20.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,12,18].Perm [9,12,18,3]))
    exact LooseTransport20.R3X9X12X18.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,12,34].Perm [9,34,12,3]))
    exact LooseTransport20.R3X9X12X34.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,12,48].Perm [9,48,12,3]))
    exact LooseTransport20.R3X9X12X48.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,9,20,34].Perm [9,20,34,3]))
    exact LooseTransport20.R3X9X20X34.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,12,17,34].Perm [3,17,34,12]))
    exact LooseTransport20.R3X12X17X34.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,12,17,40].Perm [3,17,40,12]))
    exact LooseTransport20.R3X12X17X40.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,12,18,33].Perm [3,12,18,33]))
    exact LooseTransport20.R3X12X18X33.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv
  · obtain ⟨e,j,f,g,he,hj,hf,hg,hN,het,hjs,hfu,hgv⟩ := unpack hH (hw.trans (by decide +kernel : [3,12,18,40].Perm [3,40,12,18]))
    exact LooseTransport20.R3X12X18X40.excluded hH ht hm hQ hQ4 ha he hj hf hg hN hV hMask het hjs hfu hgv

theorem actual_4444_remaining {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h4 : ∀ e∈H.star a,twoHits (clear H Q) e=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) :
    let K := clear H Q
    ∃ V, V.Perm K.edges ∧
     (((((triples7 K).map (fun w=>physicalTripleMask w V)).Perm Common.model) ∧
         ∃ row∈remainingCommon,(reorderedCodes H K a V).Perm row) ∨
      ((((triples7 K).map (fun w=>physicalTripleMask w V)).Perm Loose.model) ∧
         ∃ row∈remainingLoose,(reorderedCodes H K a V).Perm row)) := by
  obtain ⟨V,hV,hor⟩ := actual_4444_relabelled hH ht hm hQ hQ4 ha hFree h4 h3
  refine ⟨V,hV,?_⟩
  rcases hor with ⟨hmV,row,hr,hw⟩|⟨hmV,row,hr,hw⟩
  · rcases List.mem_append.mp (exhaustiveCommon.symm.subset hr) with h|h
    · exact False.elim (excludeCommon hH ht hm hQ hQ4 ha hV hmV h hw)
    · exact Or.inl ⟨hmV,row,h,hw⟩
  · rcases List.mem_append.mp (exhaustiveLoose.symm.subset hr) with h|h
    · exact False.elim (excludeLoose hH ht hm hQ hQ4 ha hV hmV h hw)
    · exact Or.inr ⟨hmV,row,h,hw⟩
#print axioms actual_4444_remaining

theorem actual_4444_excluded {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h4 : ∀ e∈H.star a,twoHits (clear H Q) e=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) : False := by
  obtain ⟨_,_,h⟩ := actual_4444_remaining hH ht hm hQ hQ4 ha hFree h4 h3
  rcases h with ⟨_,r,hr,_⟩|⟨_,r,hr,_⟩
  · simp [remainingCommon] at hr
  · simp [remainingLoose] at hr
#print axioms actual_4444_excluded
end ShanRankNineArithmetic.B51Geometry.Four4444.Progress
