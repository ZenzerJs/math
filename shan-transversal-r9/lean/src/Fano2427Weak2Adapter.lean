import Fano2427NumericAdapter

set_option autoImplicit false
namespace ShanDenseSearch.Fano2427Weak2
open Fano2424.DAG Fano2424.Fast

theorem choice_index {d j : Nat} (hd : d < 16) (hj : j < 7) : 7*d+j < 112 := by omega
theorem choice_index_ok {d j : Nat} (hd : d < 16) (hj : j < 7) : 7*d+j < 128 :=
  Nat.lt_trans (choice_index hd hj) (by decide)

theorem extend16 {D : Dom} {E : Nat} {H : List Mask} {m : Nat → Nat} {lo len data : Nat}
    (hsz : D.size = 16)
    (eok : eco D E=true) (coh : Coherent 4 H)
    (sub : Fano2424.seed ⊆ H) (h7 : H7 D H)
    (hp : Prefix D H m lo)
    (hc : batch 16 E m lo len data=true) : Prefix D H m (lo+len) := by
  have h : batch D.size E m lo len data=true := by simpa only [hsz] using hc
  exact Fano2424.Fast.extend eok coh sub h7 hp h

#print axioms choice_index_ok
#print axioms extend16
end ShanDenseSearch.Fano2427Weak2
