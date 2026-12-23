import Std
namespace ShanDenseSearch

abbrev Mask := Nat
abbrev Slot := Bool × List Mask

def disjoint (a b : Mask) : Bool := (a &&& b) == 0

def linearPair (a b : Mask) : Bool :=
  let i := a &&& b
  (i &&& (i - 1)) == 0

def admissible (cap : Nat) (old : List Mask) (t : Mask) : Bool :=
  old.all (linearPair t) &&
  let d := old.filter (disjoint t)
  d.all (fun u =>
    let e := d.filter (disjoint u)
    e.length <= cap &&
    e.all (fun v =>
      ((old.filter (disjoint (u ||| v))).length < cap) &&
      e.all (fun w => !(disjoint v w))))

def vertices : List Nat := List.range 14

def degree (edges : List Mask) (i : Nat) : Nat :=
  (edges.filter (fun t => t.testBit i)).length

def minDegree (edges : List Mask) : Bool :=
  vertices.all (fun i => degree edges i >= 4)

def slotUnion (s : Slot) : Mask := s.2.foldl (· ||| ·) 0

def live (slots : List Slot) (side : Bool) : List Slot :=
  slots.filter (fun s => s.1 == side && !s.2.isEmpty)

def enough (old : List Mask) (slots : List Slot) (needF needA : Nat) : Bool :=
  let f := live slots true
  let a := live slots false
  f.length >= needF && a.length >= needA &&
  let mf := f.map slotUnion
  let ma := a.map slotUnion
  vertices.all (fun i => degree old i
    + min needF (degree mf i) + min needA (degree ma i) >= 4)

def trim (cap : Nat) (old : List Mask) (t : Mask) (slots : List Slot) : List Slot :=
  slots.map (fun (k, opts) => (k, opts.filter (fun q => linearPair t q && admissible cap (t :: old) q)))

def search (cap : Nat) : Nat → List Mask → List Slot → Nat → Nat → Bool
  | _, old, _, 0, 0 => minDegree old
  | 0, _, _, _, _ => false
  | _ + 1, _, [], _, _ => false
  | fuel + 1, old, (kind, opts) :: more, needF, needA =>
      enough old ((kind, opts) :: more) needF needA &&
      (let nf := if kind then needF - 1 else needF
       let na := if kind then needA else needA - 1
       (((if kind then needF else needA) > 0) &&
         opts.any (fun t => admissible cap old t &&
           search cap fuel (t :: old) (trim cap old t more) nf na))
       || search cap fuel old more needF needA)

def run (cap : Nat) (old : List Mask) (slots : List Slot) (needF needA : Nat) : Bool :=
  let slots := slots.map (fun (k, o) => (k, o.filter (admissible cap old)))
  search cap slots.length old slots needF needA

def chooseTwo (xs : List Nat) : List Mask :=
  xs.flatMap (fun i => ((xs.filter (i < ·)).map (fun j => ((1 : Nat) <<< i) ||| (1 <<< j))))

def slotFamily (seed : List Mask) (U V : List Nat) : List Slot :=
  let f := (chooseTwo V).filter (fun t => seed.all (linearPair t))
  let a := (chooseTwo U).filter (fun t => seed.all (linearPair t))
  f.map (fun p => (true, U.map (fun u => p ||| (1 <<< u)))) ++
  a.map (fun p => (false, V.map (fun v => p ||| (1 <<< v))))

def fanoSeed : List Mask := [896, 3200, 12416, 5376]
def aSeed (u : Nat) : List Mask := [7, 56] ++ ([73, 82, 100].take (u - 2))
def seedOK (cap : Nat) : List Mask → Bool
  | [] => true
  | t :: ts => admissible cap ts t && seedOK cap ts

def fanoRow (m u w : Nat) : Bool :=
  let seed := aSeed u ++ fanoSeed
  seedOK 4 seed && run 4 seed (slotFamily seed (List.range 7) ((List.range 7).map (· + 7))) w (m - 4 - u - w)

theorem empty_fails : run 4 [] [] 0 0 = false := by decide +kernel
#print axioms empty_fails

set_option maxHeartbeats 0 in
theorem fano_row_24_5_9 : fanoRow 24 5 9 = false := by decide +kernel
#print axioms fano_row_24_5_9
end ShanDenseSearch

