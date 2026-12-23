import ShanDenseFanoSemanticCensus
import ShanDenseFanoSplit
import FanoMRV

namespace ShanDenseSearch.Fano2435

def seed := aSeed 3 ++ fanoSeed
def slots := slotFamily seed ShanDenseSemantics.ALabels ShanDenseSemantics.FLabels
def parts := splitF slots 5
def domains (P : List Slot) := (P.map Prod.snd).toArray

theorem rosterShape : parts.length = 126 ∧ parts.all (fun p =>
    p.length == 17 && p.countP Prod.fst == 5 && p.countP (fun s => !s.1) == 12) = true := by
  decide +kernel

private theorem fit_length {L Z} (h : Fits L Z) : Z.length ≤ L.length := by
  induction h with
  | nil => simp
  | skip a _ ih => simp; omega
  | take k o t ht _ ih => simpa using ih

private theorem p_count_length (Z : List (Bool × Mask)) :
    pCount Z false (fun _ => true) + pCount Z true (fun _ => true) = Z.length := by
  induction Z with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨j,t⟩ := z
    cases j <;> simp [pCount] at * <;> omega

private theorem hit_full {L Z} (h : Fits L Z) (eq : Z.length = L.length) :
    ∀ a ∈ L, ∃ t ∈ a.2, (a.1,t) ∈ Z := by
  induction h with
  | nil => simp
  | skip a h ih =>
    have hle := fit_length h
    simp at eq
    omega
  | take j opts t ht hf ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨t,ht,List.mem_cons_self⟩
    · obtain ⟨v,hv,hz⟩ := ih (by simpa using eq) a ha
      exact ⟨v,hv,List.mem_cons_of_mem _ hz⟩

open ShanDenseSemantics

theorem physical_part {H E : List Mask} (h : FanoSemanticRow 24 3 5 H E) :
    ∃ P ∈ parts, Coherent 4 H ∧ seed.Nodup ∧ seed ⊆ H ∧
      ∀ (d : Nat) opts, (domains P)[d]? = some opts → ∃ t ∈ opts, t ∈ H := by
  have hb : (seed ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨hsN,heN,hsE⟩ := List.nodup_append.mp hb
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hfit,hperm,hcnt⟩ := mixedFits heN he hs sep h.triples h.linear h.pureA h.pureF
  have cf : pCount Z true (fun _ => true) = 5 := (hcnt true).trans h.countF
  have ca : pCount Z false (fun _ => true) = 12 := (hcnt false).trans h.countA
  have hh := p_count_length Z
  obtain ⟨P,hP,fit⟩ := fits_splitF hfit
  rw [cf] at hP
  change P ∈ parts at hP
  have hlen := (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp rosterShape.2 P hP)).1)).1
  have plen : P.length = 17 := by simpa using hlen
  have length : Z.length = P.length := by omega
  refine ⟨P,hP,coherent_of_semantics h.triples h.linear h.noFour h.residue,hsN,hs,?_⟩
  intro d opts hd
  have hm : opts ∈ P.map Prod.snd := by
    obtain ⟨i,hi⟩ := Array.getElem?_eq_some_iff.mp hd
    rw [← hi]; exact List.getElem_mem (l := P.map Prod.snd) (n := d) i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨t,ht,hZ⟩ := hit_full fit length a ha
  exact ⟨t,ht,he (hperm.mem_iff.mp (List.mem_map.mpr ⟨(a.1,t),hZ,rfl⟩))⟩

theorem excluded_of_roster (hc : ∀ P ∈ parts, ∃ plan fuel ix,
    FanoMRV.check 4 (domains P) plan fuel ix seed = true)
    {H E : List Mask} (h : FanoSemanticRow 24 3 5 H E) : False := by
  obtain ⟨P,hP,coh,nd,sh,hits⟩ := physical_part h
  obtain ⟨plan,fuel,ix,ok⟩ := hc P hP
  exact FanoMRV.impossible coh hits nd sh ok

#print axioms physical_part
#print axioms excluded_of_roster
end ShanDenseSearch.Fano2435
