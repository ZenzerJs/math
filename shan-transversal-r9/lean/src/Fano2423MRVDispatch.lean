import Fano2423OrbitRoots
import FanoMRV
namespace ShanDenseSearch.Fano2423Orbit
open ShanDenseSearch.FanoMRV

def Hits (H : List Mask) : Prop :=
  ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H

def Certified : List (List Mask) → Prop
  | [] => True
  | F :: tail => (∀ {H : List Mask}, Coherent 4 H → Hits H → F ++ seed ⊆ H → False)
     ∧ Certified tail

theorem certified_excludes {L : List (List Mask)} {F : List Mask}
    (h : Certified L) (hF : F ∈ L) {H : List Mask} (coh : Coherent 4 H) (hits : Hits H)
    (sub : F ++ seed ⊆ H) : False := by
  induction L with
  | nil => simp at hF
  | cons f fs ih =>
    rcases List.mem_cons.mp hF with rfl | hmem
    · exact h.1 coh hits sub
    · exact ih h.2 hmem

theorem numeric_excludes {i : Nat} {F H : List Mask}
    (hlen : F.length = 3) (hp : F.Perm (representatives[i]?.getD []))
    (coh : Coherent 4 H) (hits : Hits H) (sub : F ++ seed ⊆ H)
    (cert : Certified representatives.toList) : False := by
  cases he : representatives[i]? with
  | none =>
    simp [he] at hp
    subst F
    simp at hlen
  | some f =>
    have hf : f ∈ representatives.toList := by
      obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp he
      rw [← eq]
      exact List.getElem_mem (n := i) (by exact hi)
    apply certified_excludes cert hf coh hits
    have hp' : F.Perm f := by simpa [he] using hp
    exact (hp'.append_right seed).symm.subset.trans sub

#print axioms numeric_excludes
end ShanDenseSearch.Fano2423Orbit
