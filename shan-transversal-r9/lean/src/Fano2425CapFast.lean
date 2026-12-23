import Fano2424Fast
set_option autoImplicit false
namespace ShanDenseSearch.Fano2425Compress.CapFast
open Fano2424.DAG Fano2424.Fast
def step (n E : Nat) (m : Nat → Nat) (i r : Nat) : Bool :=
  if r.testBit 147 then direct E (m i) [xi r 0,xi r 1,xi r 2,xi r 3,xi r 4,xi r 5,xi r 6]
  else Fano2424.Fast.step n E m i r
theorem step_sound {D : Dom} {E : Nat} {H : List Mask} {m : Nat → Nat} {i r : Nat}
    (eok : eco D E=true) (coh : Coherent 4 H) (sub : Fano2424.seed ⊆ H) (h7 : H7 D H)
    (ih : ∀ k<i, Dead D H (m k)) (h : step D.size E m i r=true) : Dead D H (m i) := by
  unfold step at h
  split at h
  · exact direct_dead eok coh sub h
  · exact Fano2424.Fast.step_sound eok coh sub h7 ih h
def batch (n E : Nat) (m : Nat → Nat) (lo len data : Nat) :=
  (List.range len).all fun k => step n E m (lo+k) ((data >>> (148*k)) &&& (2^148-1))
theorem extend {D : Dom} {E : Nat} {H : List Mask} {m : Nat → Nat} {lo len data : Nat}
    (eok : eco D E=true) (coh : Coherent 4 H)
    (sub : Fano2424.seed ⊆ H) (h7 : H7 D H) (hp : Prefix D H m lo)
    (h : batch D.size E m lo len data=true) : Prefix D H m (lo+len) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases b : i < lo
    · exact hp i b
    · let j := i-lo
      have hj : j < len := by omega
      have he : lo+j=i := by omega
      apply step_sound eok coh sub h7 (fun k hk => ih k hk (by omega))
      rw [← he]
      exact List.all_eq_true.mp h j (List.mem_range.mpr hj)
#print axioms extend
end ShanDenseSearch.Fano2425Compress.CapFast
