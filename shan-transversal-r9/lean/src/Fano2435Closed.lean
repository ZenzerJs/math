import Fano235Transport
import F2435Rep0
import F2435Rep1
import F2435Rep2
import F2435Rep3
import F2435Rep4
import F2435Rep5
import F2435Rep6
import F2435Rep7
import F2435Rep8
import F2435Rep9
import F2435Rep10
import F2435Rep11
import F2435Rep12
import F2435Rep13
import F2435Rep14
import F2435Rep15
import F2435Rep16
import F2435Rep17
import F2435Rep18
import F2435Rep19
import F2435Rep20
import F2435Rep21
import F2435Rep22
import F2435Rep23
namespace ShanDenseSearch.Fano235
open ShanDenseSemantics

def Certified : List (List Mask) → Prop
  | [] => True
  | R :: Rs => (∀ {H : List Mask}, Coherent 4 H → Fano2435.Hits R H →
      Fano2435.seed ⊆ H → False) ∧ Certified Rs

set_option maxRecDepth 10000 in
theorem verified_representatives : Certified representatives :=
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep0.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep1.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep2.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep3.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep4.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep5.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep6.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep7.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep8.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep9.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep10.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep11.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep12.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep13.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep14.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep15.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep16.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep17.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep18.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep19.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep20.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep21.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep22.excluded coh hits sub),
    ⟨(fun coh hits sub => ShanDenseSearch.Fano2435.Rep23.excluded coh hits sub),
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem certified_at {L : List (List Mask)} (h : Certified L)
    {R : List Mask} (hm : R ∈ L)
    {H : List Mask} (coh : Coherent 4 H) (hits : Fano2435.Hits R H)
    (sub : Fano2435.seed ⊆ H) : False := by
  induction L with
  | nil => simp at hm
  | cons r rs ih =>
    rcases List.mem_cons.mp hm with rfl|rest
    · exact h.1 coh hits sub
    · exact ih h.2 rest

theorem fano2435_excluded {H E : List Mask} (h : FanoSemanticRow 24 3 5 H E) : False :=
  excluded_of_24_certificates (fun _ hm {_} coh hits sub =>
    certified_at verified_representatives hm coh hits sub) h
#print axioms fano2435_excluded
end ShanDenseSearch.Fano235
