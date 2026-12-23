import ShanDenseFanoSemanticCensus
namespace ShanDenseSemantics.FanoDiagonalCensus

abbrev RowOff (m w : Nat) := ∀ {H E : List Mask}, FanoSemanticRow m 2 w H E → False
/-- The exact existential conclusion of the earlier Fano20Physical.witness_in_eight.
    Its original physical inputs and historical18 certificate are not proved here. -/
def OldEight : Prop :=
  ∃ m w, (m = 24 ∨ m = 25) ∧ 4 ≤ w ∧ w ≤ 7 ∧ ∃ K E, FanoSemanticRow m 2 w K E

def WitnessIn (L : List (Nat × Nat)) : Prop :=
  ∃ m w, (m,w) ∈ L ∧ ∃ K E, FanoSemanticRow m 2 w K E

def original : List (Nat × Nat) := [(24,4),(24,5),(24,6),(24,7),(25,4),(25,5),(25,6),(25,7)]
def seven : List (Nat × Nat) := [(24,4),(24,5),(24,6),(24,7),(25,5),(25,6),(25,7)]
def six : List (Nat × Nat) := [(24,4),(24,5),(24,6),(24,7),(25,6),(25,7)]
def five : List (Nat × Nat) := [(24,5),(24,6),(24,7),(25,6),(25,7)]

theorem old_exact : OldEight ↔ WitnessIn original := by
  constructor
  · rintro ⟨m,w,hm,lo,hi,K,E,h⟩
    exact ⟨m,w,by simp [original]; omega,K,E,h⟩
  · rintro ⟨m,w,hm,K,E,h⟩
    simp [original] at hm
    exact ⟨m,w,by omega,by omega,by omega,K,E,h⟩

theorem eraseRow {L : List (Nat × Nat)} {m w : Nat} (hn : L.Nodup)
    (off : RowOff m w) (old : WitnessIn L) : WitnessIn (L.erase (m,w)) := by
  obtain ⟨a,b,hm,K,E,h⟩ := old
  have ne : (a,b) ≠ (m,w) := by
    intro eq
    cases eq
    exact off h
  exact ⟨a,b,(List.Nodup.mem_erase_iff hn).mpr ⟨ne,hm⟩,K,E,h⟩

theorem from2524 (h : RowOff 25 4) (old : OldEight) : WitnessIn seven := by
  have eq : original.erase (25,4) = seven := by decide +kernel
  exact eq ▸ eraseRow (by decide +kernel : original.Nodup) h (old_exact.mp old)

theorem then2525 (h : RowOff 25 5) (old : WitnessIn seven) : WitnessIn six := by
  have eq : seven.erase (25,5) = six := by decide +kernel
  exact eq ▸ eraseRow (by decide +kernel : seven.Nodup) h old

theorem then2424 (h : RowOff 24 4) (old : WitnessIn six) : WitnessIn five := by
  have eq : six.erase (24,4) = five := by decide +kernel
  exact eq ▸ eraseRow (by decide +kernel : six.Nodup) h old

#print axioms old_exact
#print axioms then2424
end ShanDenseSemantics.FanoDiagonalCensus
