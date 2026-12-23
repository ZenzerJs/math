import Fano2423Symmetry
namespace ShanDenseSearch.Fano2423Orbit

def seed : List Mask := aSeed 2 ++ fanoSeed

def decode (n : Nat) (i : ShanDenseSemantics.Label) : ShanDenseSemantics.Label :=
  ⟨((n >>> (4 * i.val)) &&& 15) % 14, Nat.mod_lt _ (by decide)⟩

def validMap (n : Nat) : Bool :=
  let f := decode n
  ((List.finRange 14).map f).Nodup &&
  (List.finRange 14).all (fun i => ((f i).val < 7) == (i.val < 7)) &&
  (seed.map (ShanDenseSemantics.renameMask f)).isPerm seed

def representatives : Array (List Mask) := ⟨[[1537,2305,8450],[1544,2305,8450],[1537,2305,8456],[1544,2305,8456],[1552,2305,8456],[2305,2562,8450],[2305,2564,8450],[2305,2568,8450],[2305,2562,8456],[2305,2568,8456],[2305,2576,8456],[2305,8450,9217],[2305,8450,9220],[2305,8450,9224],[2305,8456,9217],[2305,8456,9218],[2305,8456,9232],[2305,8450,10244],[2305,8450,10248],[2305,8456,10242],[1537,2305,2562],[1537,2305,2568],[1544,2305,2562],[1537,2305,4610],[1537,2305,4616],[1544,2305,4609],[1544,2305,4610],[1544,2305,4624],[1537,2305,8706],[1537,2305,8712],[1544,2305,8705],[1544,2305,8706],[1544,2305,8720],[2305,2562,4609],[2305,2562,4612],[2305,2562,4616],[2305,2568,4609],[2305,2568,4610],[2305,2568,4624],[2305,2562,8705],[2305,2562,8708],[2305,2562,8712],[2305,2568,8705],[2305,2568,8706],[2305,2568,8720],[2305,2562,9217],[2305,2562,9218],[2305,2562,9220],[2305,2562,9224],[2305,2568,9217],[2305,2568,9218],[2305,2568,9224],[2305,2568,9232],[2305,2562,6148],[2305,2562,6152],[2305,2568,6146],[2305,2568,6160],[2305,2562,10244],[2305,2562,10248],[2305,2568,10242],[2305,2568,10256],[2305,4609,9217],[2305,4609,9218],[2305,4609,9224],[2305,4610,9224],[2305,4609,10242],[2305,4609,10248],[2305,4610,10242],[2305,4610,10244],[2305,4610,10248],[2305,4616,10242],[2305,4616,10248],[2305,4616,10256],[2305,6146,8705],[2305,6152,8705],[2305,6148,8706],[2305,6152,8706],[2305,6146,8712],[2305,8705,10242],[2305,8705,10248],[2305,8706,10244],[2305,8706,10248],[2305,8712,10242],[2305,8712,10256],[2561,8706,10244],[2561,8706,10248]]⟩

def choices (p : Mask) : List Mask := (List.range 7).map (fun u => p ||| (1 <<< u))

def prefixes (p q r : Mask) : List (List Mask) :=
  (choices p).flatMap fun a =>
    if !admissible 4 seed a then [] else
      (choices q).flatMap fun b =>
        if !admissible 4 (a :: seed) b then [] else
          ((choices r).filter (admissible 4 (b :: a :: seed))).map fun c => [a,b,c]

def checkWitness (p : List Mask) (w : Nat × Nat) : Bool :=
  validMap w.1 &&
  ((p.map (ShanDenseSemantics.renameMask (decode w.1))).isPerm
    (representatives[w.2]?.getD []))

def checkRow (p q r : Mask) (ws : List (Nat × Nat)) : Bool :=
  let ps := prefixes p q r
  (ps.length == ws.length) && (List.zipWith checkWitness ps ws).all id

end ShanDenseSearch.Fano2423Orbit
