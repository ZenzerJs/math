import Fano2435Closed
namespace ShanDenseSearch.HistoricalDiagonal22
open ShanDenseSemantics Fano235
set_option maxRecDepth 16000
set_option maxHeartbeats 0
local notation "seed" => Fano2435.seed
local notation "domains" => Fano2435.domains
def parts2536 := splitF Fano2435.slots 6
theorem shape2536 : parts2536.length = 84 ∧ parts2536.all (fun p =>
    p.length == 18 && p.countP Prod.fst == 6 && p.countP (fun s => !s.1) == 12) = true := by decide +kernel
theorem parts2536_exact : parts2536 = (Fano235.combinations 6 Fano235.axes).map Fano235.slotsOf :=
  by decide +kernel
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

theorem physical_part2536 {H E : List Mask} (h : FanoSemanticRow 25 3 6 H E) :
    ∃ P ∈ parts2536, Coherent 4 H ∧ seed.Nodup ∧ seed ⊆ H ∧
      ∀ (d : Nat) opts, (domains P)[d]? = some opts → ∃ t ∈ opts, t ∈ H := by
  have hb : (seed ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨hsN,heN,hsE⟩ := List.nodup_append.mp hb
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hfit,hperm,hcnt⟩ := mixedFits heN he hs sep h.triples h.linear h.pureA h.pureF
  have cf : pCount Z true (fun _ => true) = 6 := (hcnt true).trans h.countF
  have ca : pCount Z false (fun _ => true) = 12 := (hcnt false).trans h.countA
  have hh := p_count_length Z
  obtain ⟨P,hP,fit⟩ := fits_splitF hfit
  rw [cf] at hP
  change P ∈ parts2536 at hP
  have hlen := (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp shape2536.2 P hP)).1)).1
  have plen : P.length = 18 := by simpa using hlen
  have length : Z.length = P.length := by omega
  refine ⟨P,hP,coherent_of_semantics h.triples h.linear h.noFour h.residue,hsN,hs,?_⟩
  intro d opts hd
  have hm : opts ∈ P.map Prod.snd := by
    obtain ⟨i,hi⟩ := Array.getElem?_eq_some_iff.mp hd
    rw [← hi]; exact List.getElem_mem (l := P.map Prod.snd) (n := d) i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨t,ht,hZ⟩ := hit_full fit length a ha
  exact ⟨t,ht,he (hperm.mem_iff.mp (List.mem_map.mpr ⟨(a.1,t),hZ,rfl⟩))⟩

private theorem combos_cons {k : Nat} {xs B : List Mask} {x : Mask} (h : B ∈ combinations k xs) :
    B ∈ combinations k (x::xs) := by
  cases k with
  | zero => simpa [combinations] using h
  | succ k => exact List.mem_append_right _ h

private theorem local_tail {k : Nat} {xs B : List Mask} (h : B ∈ combinations (k+1) xs) :
    B.tail ∈ combinations k xs := by
  induction xs generalizing B with
  | nil => simp [combinations] at h
  | cons a xs ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨C,hC,rfl⟩ := List.mem_map.mp h
      exact combos_cons hC
    · exact combos_cons (ih h)


theorem physical2536 {H E : List Mask} (h : FanoSemanticRow 25 3 6 H E) : False := by
  obtain ⟨P,hP,_,_,_,hroot⟩ := physical_part2536 h
  rw [parts2536_exact] at hP
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hP
  have hb5 := local_tail hB
  have inc : B.tail ⊆ B := by
    cases B with
    | nil => simp
    | cons b bs => exact fun _ hx => List.mem_cons_of_mem _ hx
  have h6 : Fano235.Hits B H := hroot
  have h5 : Fano235.Hits B.tail H := by
    rw [Fano235.hits_iff] at h6 ⊢
    intro opts hm
    apply h6 opts
    rcases List.mem_append.mp hm with f|a
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp f
      exact List.mem_append_left _ (List.mem_map.mpr ⟨b,inc hb,rfl⟩)
    · exact List.mem_append_right _ a
  obtain ⟨p,R,hR,per⟩ := Fano235.orbit_of_root hb5
  let g := fRename8 p
  have row : FanoSemanticRow 25 3 6 (H.map g) (E.map g) :=
    h.renameRow (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p) (fPerm8_side p)
      (List.isPerm_iff.mp (Fano235.seed_fixed p))
  have co := coherent_of_semantics row.triples row.linear row.noFour row.residue
  have sub : Fano2435.seed ⊆ H.map g :=
    fun t ht => row.perm.mem_iff.mp (List.mem_append_left _ ht)
  have transported := Fano235.transport_hits hb5 per h5
  have hits : Fano2435.Hits R (H.map g) := by
    simpa [Fano235.Hits,Fano2435.Hits,Fano235.block_same] using transported
  exact Fano235.certified_at Fano235.verified_representatives hR co hits sub
#print physical2536
#print axioms physical2536
end ShanDenseSearch.HistoricalDiagonal22
