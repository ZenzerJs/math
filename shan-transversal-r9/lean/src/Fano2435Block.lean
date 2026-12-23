import Fano2435Physical
namespace ShanDenseSearch.Fano2435
def aPairs : List Nat := [17,33,10,18,34,66,12,20,36,68,80,96]
def fOpts (p : Nat) := (List.range 7).map (fun u => p ||| (1 <<< u))
def aOpts (p : Nat) := (List.range 7).map (fun v => p ||| (1 <<< (v+7)))
def block (ps : List Nat) : Array (List Nat) := (ps.map fOpts ++ aPairs.map aOpts).toArray
def Hits (ps : List Nat) (H : List Nat) :=
  ∀ (d : Nat) opts, (block ps)[d]? = some opts → ∃ t ∈ opts, t ∈ H
end ShanDenseSearch.Fano2435
