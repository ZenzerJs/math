import Fano2426NumericBase
import Fano2425CapFast

set_option autoImplicit false
namespace ShanDenseSearch.Fano2426Cap012
open Fano2424.DAG Fano2424.Fast

theorem choice_address_fit {n d j : Nat} (hn : n ≤ 17) (hd : d < n) (hj : j < 7) : 7*d+j < 128 := by omega

theorem extend_exact {D : Dom} {E n : Nat} {H : List Mask} {m : Nat → Nat}
    {lo len data : Nat} (hsz : D.size = n) (eok : eco D E=true)
    (coh : Coherent 4 H) (sub : Fano2424.seed ⊆ H)
    (h7 : H7 D H) (hp : Prefix D H m lo)
    (hc : Fano2425Compress.CapFast.batch n E m lo len data=true) :
    Prefix D H m (lo+len) := by
  have h : Fano2425Compress.CapFast.batch D.size E m lo len data=true := by
    simpa only [hsz] using hc
  exact Fano2425Compress.CapFast.extend eok coh sub h7 hp h

#print axioms choice_address_fit
#print axioms extend_exact
end ShanDenseSearch.Fano2426Cap012
