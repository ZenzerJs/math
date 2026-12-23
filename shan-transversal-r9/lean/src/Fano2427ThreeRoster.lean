import Fano2427PhysicalClosed
namespace ShanDenseSearch.Fano2427Replay22
open ShanDenseSemantics
abbrev ModernRowOff (m w : Nat) : Prop := ∀ {H E : List Mask}, FanoSemanticRow m 2 w H E → False

/-- The exact three-row historical roster, with only the two older compact rows supplied. -/
theorem modern_three_of_pair
    (old24 : ModernRowOff 24 6) (old25 : ModernRowOff 25 7) :
    ∀ m w : Nat, (m,w) ∈ ([(24,6),(24,7),(25,7)] : List (Nat × Nat)) → ModernRowOff m w := by
  intro m w h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact @old24
  · cases h; exact @fano2427_excluded
  · cases h; exact @old25

#print axioms modern_three_of_pair
end ShanDenseSearch.Fano2427Replay22
