import ShanDenseFanoCut
namespace ShanDenseSearch.Split2549
def state : CutState :=
  let seed := aSeed 4 ++ fanoSeed
  let ls := slotFamily seed (List.range 7) ((List.range 7).map (· + 7))
  let L := ls.map (fun (k,o) => (k,o.filter (admissible 4 seed)))
  {fuel:=L.length, old:=seed, slots:=L, nf:=9, na:=8}
def cells (d : Nat) := frontier 4 d state
theorem correct (d : Nat) : fanoRow 25 4 9 = (seedOK 4 (aSeed 4 ++ fanoSeed) && (cells d).any (cutEval 4)) := by
  rw [cells,frontier_correct]; rfl
theorem close (d : Nat) (h : ∀ i < (cells d).length, cutAt 4 (cells d) i = false) :
    fanoRow 25 4 9 = false := by rw [correct d,cutAny_false h]; simp
#eval (cells 1).length
#eval (cells 2).length
#eval (cells 3).length
#print axioms close
end ShanDenseSearch.Split2549
