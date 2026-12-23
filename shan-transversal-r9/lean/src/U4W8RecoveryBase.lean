import ShanDenseFano2449CanonCut

namespace ShanDenseSearch
open ShanDenseSemantics

def fKey (t : Mask) : Mask := t &&& 16256

def fKeys : List Mask := [2304,8448,1536,2560,4608,8704,9216,6144,10240]

def fPerm8 (p : Fin 6) (i : Label) : Label :=
  let tables : List (List Label) :=
    [[7,8,9,10,11,12,13],[7,8,9,12,13,10,11],[7,10,11,8,9,12,13],
     [7,10,11,12,13,8,9],[7,12,13,8,9,10,11],[7,12,13,10,11,8,9]]
  if 7 ≤ i.val then (((tables[p.val]?).getD [])[i.val-7]?).getD i
  else i

def fRename8 (p : Fin 6) (t : Mask) : Mask := renameMask (fPerm8 p) t

set_option maxHeartbeats 0 in
theorem fPerm8_inj : ∀ p : Fin 6, Function.Injective (fPerm8 p) := by
  change ∀ p : Fin 6, ∀ i j : Label, fPerm8 p i = fPerm8 p j → i = j
  decide +kernel

set_option maxHeartbeats 0 in
theorem fPerm8_surj : ∀ p : Fin 6, Function.Surjective (fPerm8 p) := by
  change ∀ p : Fin 6, ∀ j : Label, ∃ i : Label, fPerm8 p i = j
  decide +kernel

theorem fPerm8_side : ∀ p : Fin 6, ∀ i : Label,
  (fPerm8 p i).val < 7 ↔ i.val < 7 := by decide +kernel

theorem fPerm8_seed : ∀ p : Fin 6, (seed2449.map (fRename8 p)).isPerm seed2449 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem fKey_orbit : ∀ k ∈ fKeys, ∃ p : Fin 6,
    fRename8 p k = 1536 ∨ fRename8 p k = 2560 := by
  have h : ∀ j : Fin 9, ∃ p : Fin 6,
      fRename8 p (fKeys[j.val]?.getD 0) = 1536 ∨
      fRename8 p (fKeys[j.val]?.getD 0) = 2560 := by decide +kernel
  intro k hk
  obtain ⟨j,hj,hk⟩ := List.mem_iff_getElem.mp hk
  have jj : j < 9 := by simpa [fKeys] using hj
  have he : fKeys[j]? = some k := List.getElem?_eq_some_iff.mpr ⟨hj,hk⟩
  simpa [he] using h ⟨j,jj⟩

def rowCandidatesU4 : List Mask := rowslots2449.flatMap Prod.snd

def fTable8 : Bool :=
  (List.finRange 6).all fun p => rowCandidatesU4.all fun t =>
    (fKey (fRename8 p t) == fRename8 p (fKey t)) &&
    (hasTwoOn FLabels (fRename8 p t) == hasTwoOn FLabels t)

end ShanDenseSearch
