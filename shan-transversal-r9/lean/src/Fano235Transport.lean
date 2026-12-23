import Fano235Orbit
import Fano2435Block
namespace ShanDenseSearch.Fano235
open ShanDenseSemantics

def aDomains : List (List Mask) :=
  ((chooseTwo ALabels).filter (fun p => seed.all (linearPair p))).map
    (fun p => FLabels.map (fun v => p ||| (1 <<< v)))

def slotsOf (B : List Mask) : List Slot :=
  B.map (fun a => (true,options a)) ++ aDomains.map (false,·)

def domainsOf (B : List Mask) : Array (List Mask) := Fano2435.domains (slotsOf B)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem parts_exact : Fano2435.parts = (combinations 5 axes).map slotsOf := by decide +kernel

theorem adomain_len : aDomains.length = 12 := by decide +kernel

set_option maxHeartbeats 0 in
theorem aOptions_invariant : ∀ p : Fin 6, ∀ i : Fin 12,
    ((aDomains[i.val]?.getD []).map (fRename8 p)).isPerm
      (aDomains[i.val]?.getD []) = true := by decide +kernel

theorem aOptions_invariant_mem {opts : List Mask} (h : opts ∈ aDomains) (p : Fin 6) :
    (opts.map (fRename8 p)).Perm opts := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  have ilt : i < 12 := by simpa [adomain_len] using hi
  have get : aDomains[i]? = some opts := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
  exact List.isPerm_iff.mp (by simpa [get] using aOptions_invariant p ⟨i,ilt⟩)

private theorem combo_common {k : Nat} {L B : List Mask} (h : B ∈ combinations k L) :
    B ⊆ L := by
  induction L generalizing k B with
  | nil =>
    cases k <;> simp [combinations] at h
    subst B; simp
  | cons a xs ih =>
    cases k with
    | zero => simp [combinations] at h; subst B; simp
    | succ k =>
      rw [combinations] at h
      rcases List.mem_append.mp h with hm|hm
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · simp
        · exact List.mem_cons_of_mem _ (ih hb hq)
      · exact fun x hx => List.mem_cons_of_mem _ (ih hm hx)

def Hits (B H : List Mask) : Prop :=
    ∀ (d : Nat) opts, (domainsOf B)[d]? = some opts → ∃ t ∈ opts,t ∈ H

theorem hits_iff (B H : List Mask) :
    Hits B H ↔ ∀ opts ∈ (B.map options ++ aDomains), ∃ t ∈ opts,t ∈ H := by
  have he : domainsOf B = (B.map options ++ aDomains).toArray := by
    simp [domainsOf,Fano2435.domains,slotsOf,List.map_map,Function.comp_def]
  rw [Hits,he]
  constructor
  · intro h opts ho
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ho
    exact h i opts (by simpa using (List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩))
  · intro h i opts hi
    have he' : (B.map options ++ aDomains)[i]? = some opts := by simpa using hi
    obtain ⟨ilt,eq⟩ := List.getElem?_eq_some_iff.mp he'
    exact h opts (eq ▸ List.getElem_mem ilt)

theorem transport_hits {B R H : List Mask} {p : Fin 6}
    (hB : B ∈ combinations 5 axes) (perm : (B.map (fRename8 p)).Perm R)
    (hits : Hits B H) : Hits R (H.map (fRename8 p)) := by
  rw [hits_iff] at hits ⊢
  intro opts ho
  rcases List.mem_append.mp ho with hf|ha
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    obtain ⟨b,hb,e⟩ := List.mem_map.mp (perm.mem_iff.mpr hr)
    obtain ⟨t,ht,hh⟩ := hits (options b) (List.mem_append_left _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
    refine ⟨fRename8 p t,?_,List.mem_map.mpr ⟨t,hh,rfl⟩⟩
    rw [← e, ← opts_commute_mem (combo_common hB hb) p]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  · obtain ⟨t,ht,hh⟩ := hits opts (List.mem_append_right _ ha)
    exact ⟨fRename8 p t,(aOptions_invariant_mem ha p).mem_iff.mp
       (List.mem_map.mpr ⟨t,ht,rfl⟩),List.mem_map.mpr ⟨t,hh,rfl⟩⟩

theorem block_same (R : List Mask) : domainsOf R = Fano2435.block R := by
  simp [domainsOf,Fano2435.domains,slotsOf,Fano2435.block, List.map_map,Function.comp_def,
    options]
  rfl

theorem excluded_of_24_certificates (hc : ∀ R ∈ representatives, ∀ {H : List Mask},
    Coherent 4 H → Fano2435.Hits R H → Fano2435.seed ⊆ H → False)
    {H E : List Mask} (h : FanoSemanticRow 24 3 5 H E) : False := by
  obtain ⟨P,hm,_,_,_,hits⟩ := Fano2435.physical_part h
  rw [parts_exact] at hm
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
  obtain ⟨p,R,hr,perm⟩ := orbit_of_root hB
  let g := fRename8 p
  have newRow : FanoSemanticRow 24 3 5 (H.map g) (E.map g) :=
    h.renameRow (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p)
      (fPerm8_side p) (List.isPerm_iff.mp (seed_fixed p))
  have coh := coherent_of_semantics newRow.triples newRow.linear newRow.noFour newRow.residue
  have sub : seed ⊆ H.map g := fun t ht => newRow.perm.mem_iff.mp (List.mem_append_left _ ht)
  have newHits := transport_hits hB perm hits
  have hitsRep : Fano2435.Hits R (H.map g) := by
    simpa [Hits,Fano2435.Hits,block_same] using newHits
  exact hc R hr coh hitsRep sub

#print axioms excluded_of_24_certificates
end ShanDenseSearch.Fano235
