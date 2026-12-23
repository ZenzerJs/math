import ShanDenseFanoSemanticCensus
namespace ShanDenseSearch
def aSlots (L : List Slot) := L.countP (fun s => !s.1)

theorem fitACount_le_slots {L Z} (h : Fits L Z) :
    pCount Z false (fun _ => true) ≤ aSlots L := by
  induction h with
  | nil => simp [pCount,aSlots]
  | skip a _ ih => rcases a with ⟨k,o⟩; cases k <;> simp [aSlots] at * <;> omega
  | take k o t ht _ ih => cases k <;> simp [pCount,aSlots] at * <;> omega

theorem fullA_slot_hit {L Z} (h : Fits L Z)
    (full : pCount Z false (fun _ => true) = aSlots L) :
    ∀ o, (false,o) ∈ L → ∃ t ∈ o, (false,t) ∈ Z := by
  induction h with
  | nil => simp
  | @skip L Z a h ih =>
    rcases a with ⟨k,o⟩
    cases k with
    | false =>
      have hb := fitACount_le_slots h
      simp [aSlots] at full hb
      omega
    | true =>
      have hc : pCount Z false (fun _ => true) = aSlots L := by
        simpa [aSlots] using full
      intro q hq
      exact ih hc q (by simpa using hq)
  | @take L Z k o t ht _ ih =>
    cases k with
    | false =>
      have hc : pCount Z false (fun _ => true) = aSlots L := by
        simpa [pCount,aSlots] using full
      intro q hq
      rcases List.mem_cons.mp hq with a|a
      · have eq : q = o := congrArg Prod.snd a
        exact ⟨t,eq ▸ ht,List.mem_cons_self⟩
      · obtain ⟨s,hs,hsZ⟩ := ih hc q a
        exact ⟨s,hs,List.mem_cons_of_mem _ hsZ⟩
    | true =>
      have hc : pCount Z false (fun _ => true) = aSlots L := by
        simpa [pCount,aSlots] using full
      intro q hq
      obtain ⟨s,hs,hsZ⟩ := ih hc q (by simpa using hq)
      exact ⟨s,hs,List.mem_cons_of_mem _ hsZ⟩
end ShanDenseSearch

namespace ShanDenseSemantics
open ShanDenseSearch
def fano2423APairs : List Nat := [9,17,33,65,10,18,34,66,12,20,36,68,72,80,96]
private def seed2 := aSeed 2 ++ fanoSeed
private def slots2 := slotFamily seed2 ALabels FLabels
private theorem slotShape2 : aSlots slots2 = 15 := by decide +kernel
private theorem slotPair2 : fano2423APairs.all (fun p =>
    slots2.contains (false, FLabels.map (fun v => p ||| (1 <<< v)))) = true := by decide +kernel

theorem fano2423_all_A_pairs_hit {H E : List Mask} (h : FanoSemanticRow 24 2 3 H E)
    {p : Nat} (hp : p ∈ fano2423APairs) : ∃ v ∈ FLabels, p ||| (1 <<< v) ∈ E := by
  have hbase : (seed2 ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨_,heN,hsE⟩ := List.nodup_append.mp hbase
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed2 ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed2 := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hfit,hperm,hcnt⟩ := mixedFits heN he hs sep h.triples h.linear h.pureA h.pureF
  have hfull : pCount Z false (fun _ => true) = aSlots slots2 := by
    rw [hcnt false,h.countA,slotShape2]
  have hm := List.all_eq_true.mp slotPair2 p hp
  have hslot : (false, FLabels.map (fun v => p ||| (1 <<< v))) ∈ slots2 := by simpa using hm
  obtain ⟨t,ht,htZ⟩ := fullA_slot_hit hfit hfull _ hslot
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact ⟨v,hv,hperm.mem_iff.mp (List.mem_map.mpr ⟨_,htZ,rfl⟩)⟩

#print axioms fullA_slot_hit
#print axioms fano2423_all_A_pairs_hit
end ShanDenseSemantics
