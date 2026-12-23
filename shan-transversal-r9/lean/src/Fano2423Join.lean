import Fano2423MRVDispatch
import Fano2423PrefixSource
namespace ShanDenseSearch.Fano2423Orbit
open ShanDenseSemantics

theorem domains_equal : FanoMRV.aDomains = fano2423ADomains.toArray := by decide +kernel

theorem hits_actual {H E : List Mask} (h : FanoSemanticRow 24 2 3 H E) : Hits H := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := fano2423_prefix_source h
  intro d opts he
  rw [domains_equal] at he
  exact hh d opts (by simpa using he)

theorem length_of_prefix {p q r : Mask} {F : List Mask}
    (hF : F ∈ prefixes p q r) : F.length = 3 := by
  unfold prefixes at hF
  obtain ⟨a,ha,hF⟩ := List.mem_flatMap.mp hF
  split at hF
  · simp at hF
  · obtain ⟨b,hb,hF⟩ := List.mem_flatMap.mp hF
    split at hF
    · simp at hF
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hF
      rfl

def OrbitCover : Prop :=
  ∀ {p q r : Mask} {F : List Mask},
    (p,q,r) ∈ chooseThree pairAxes → F ∈ prefixes p q r →
    ∃ n rep : Nat, Function.Injective (decode n) ∧ Function.Surjective (decode n) ∧
      (∀ i, (decode n i).val < 7 ↔ i.val < 7) ∧
      ((seed.map (renameMask (decode n))).Perm seed) ∧
      ((F.map (renameMask (decode n))).Perm (representatives[rep]?.getD []))

theorem excluded_from_certificates (certificate : Certified representatives.toList)
    (cover : OrbitCover) {H E F : List Mask} {p q r : Mask}
    (h : FanoSemanticRow 24 2 3 H E)
    (hp : (p,q,r) ∈ chooseThree pairAxes) (hF : F ∈ prefixes p q r) (sub : F ⊆ H) : False := by
  obtain ⟨n,rep,hi,hs,hside,hseed,hperm⟩ := cover hp hF
  let f := decode n
  let g := renameMask f
  have rh : FanoSemanticRow 24 2 3 (H.map g) (E.map g) := h.rename2423 f hi hs hside hseed
  have coh := coherent_of_semantics rh.triples rh.linear rh.noFour rh.residue
  have hits := hits_actual rh
  have hF' : (F.map g) ⊆ (H.map g) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨t,sub ht,rfl⟩
  have hSeed : seed ⊆ H.map g := fun e he => rh.perm.mem_iff.mp (List.mem_append_left _ he)
  have both : ((F.map g) ++ seed) ⊆ H.map g := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hF' hx
    · exact hSeed hx
  exact numeric_excludes (by simpa using length_of_prefix hF) hperm coh hits both certificate

#print axioms excluded_from_certificates
end ShanDenseSearch.Fano2423Orbit
