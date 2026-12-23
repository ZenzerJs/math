import ShanDenseFano2449Canon

namespace ShanDenseSearch

def canonState2449 : CutState :=
  let L : List Slot := (true,[2305,2308]) :: tail2449
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seed2449)))
  {fuel := L.length, old := seed2449, slots := L, nf := 9, na := 7}

def canonCut2449 (d : Nat) : List CutState := frontier 4 d canonState2449

theorem canonCover2449 (d : Nat) :
    (canonCut2449 d).any (cutEval 4) = rowCanon2449 := by
  rw [canonCut2449, frontier_correct]
  rfl

theorem complete_canonCut2449 (d : Nat)
    (h : ∀ i < (canonCut2449 d).length, cutAt 4 (canonCut2449 d) i = false) :
    rowCanon2449 = false := by
  rw [← canonCover2449 d]
  exact cutAny_false h

theorem exclude_Data2449 {H E : List Mask} (h : rowCanon2449 = false) :
    ¬ Data2449 H E := by
  intro hp
  have hfalse := (rowCanon2449_of_Data hp).symm.trans h
  simp at hfalse

set_option maxHeartbeats 0 in
theorem canonCut2449_len3 : (canonCut2449 3).length = 25 := by decide +kernel
#print axioms canonCut2449_len3
#print axioms canonCover2449
#print axioms complete_canonCut2449
#print axioms exclude_Data2449
end ShanDenseSearch

