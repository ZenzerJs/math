import Fano2424DAG
namespace ShanDenseSearch.Fano2424.DAG

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, n => (n &&& 127) :: unpack f (n >>> 7)

def decode (r : Nat) : Rule :=
  if r.testBit 0 then
    .split ((r >>> 1) &&& 31) ((List.range 7).map (fun j => (r >>> (6+20*j)) &&& 1048575)).toArray
  else .atom (unpack ((r >>> 1) &&& 31) (r >>> 6))

def bcheckN (D : Dom) (m : Nat → Nat) (lo : Nat) (ns : Array Nat) :=
 (List.range ns.size).all fun k => step D m (lo + k) (decode (ns.getD k 0))

theorem extendN {D H m lo ns} (coh : Coherent 4 H) (sub : seed ⊆ H) (h7 : H7 D H)
    (hp : Prefix D H m lo) (hb : bcheckN D m lo ns = true) : Prefix D H m (lo+ns.size) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i < lo
    · exact hp i h
    · let j := i-lo
      have hj : j < ns.size := by omega
      have he : lo+j=i := by omega
      apply step_dead coh sub h7 (fun k hk => ih k hk (by omega))
      rw [← he]
      exact List.all_eq_true.mp hb _ (List.mem_range.mpr hj)

def mget (T : Array (Array Nat)) (i : Nat) : Nat := (T.getD (i >>> 7) #[]).getD (i &&& 127) 0
#print axioms extendN
end ShanDenseSearch.Fano2424.DAG
