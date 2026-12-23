import ShanDenseFanoSemanticCensus
import ShanDenseFanoSplit
import FanoMRV

namespace ShanDenseSearch.FanoU2TwoSided
open ShanDenseSemantics

def swapTag (a : Bool × Mask) : Bool × Mask := (!a.1,a.2)
def swapSlot (a : Slot) : Slot := (!a.1,a.2)

theorem Fits.swap {L Z} (h : Fits L Z) : Fits (L.map swapSlot) (Z.map swapTag) := by
  induction h with
  | nil => exact .nil
  | skip a hf ih => exact .skip (swapSlot a) ih
  | take k opts t hmem hf ih => exact .take (!k) opts t hmem ih

theorem swap_count {Z : List (Bool × Mask)} (b : Bool) :
    pCount (Z.map swapTag) b (fun _ => true) = pCount Z (!b) (fun _ => true) := by
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    obtain ⟨j,t⟩ := a
    cases b <;> cases j <;> simp [swapTag,pCount] at * <;> assumption

def splitA (L : List Slot) (a : Nat) : List (List Slot) :=
  (splitF (L.map swapSlot) a).map (List.map swapSlot)

theorem fits_splitA {L Z} (h : Fits L Z) :
    ∃ P ∈ splitA L (pCount Z false (fun _ => true)), Fits P Z := by
  obtain ⟨P,hP,fit⟩ := fits_splitF (Fits.swap h)
  rw [swap_count true] at hP
  refine ⟨P.map swapSlot,List.mem_map.mpr ⟨P,hP,rfl⟩,?_⟩
  have hv : (Z.map swapTag).map swapTag = Z := by
    simp [List.map_map,Function.comp_def,swapTag]
  simpa only [hv] using Fits.swap fit

private theorem count_partition (Z : List (Bool × Mask)) :
    pCount Z true (fun _ => true) + pCount Z false (fun _ => true) = Z.length := by
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    obtain ⟨b,t⟩ := a
    cases b <;> simp [pCount] at * <;> omega

private theorem tag_partition (L : List Slot) :
    L.countP Prod.fst + L.countP (fun a => !a.1) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨b,t⟩ := a
    cases b <;> simp at * <;> omega

theorem splitF_shape {L P : List Slot} {w : Nat} (hm : P ∈ splitF L w) :
    P.countP Prod.fst = w ∧ P.countP (fun s => !s.1) = L.countP (fun s => !s.1) := by
  induction L generalizing w P with
  | nil =>
    cases w with
    | zero =>
      have he : P = [] := by simpa [splitF] using hm
      subst P
      simp
    | succ n => simp [splitF] at hm
  | cons slot L ih =>
    obtain ⟨b,o⟩ := slot
    cases b with
    | false =>
      obtain ⟨P',hp,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hf,ha⟩ := ih hp
      exact ⟨by simpa using hf, by simpa using ha⟩
    | true =>
      cases w with
      | zero =>
        exact ih hm
      | succ n =>
        have hm' : P ∈ (splitF L n).map ((true,o)::·) ++ splitF L (n+1) := hm
        rcases List.mem_append.mp hm' with hm'|hm'
        · obtain ⟨P',hp,rfl⟩ := List.mem_map.mp hm'
          obtain ⟨hf,ha⟩ := ih hp
          exact ⟨by simpa using hf,by simpa using ha⟩
        · exact ih hm'

theorem splitA_shape {L P : List Slot} {a : Nat} (hm : P ∈ splitA L a) :
    P.countP (fun s => !s.1) = a ∧ P.countP Prod.fst = L.countP Prod.fst := by
  obtain ⟨P',hp,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hf,ha⟩ := splitF_shape hp
  simpa [List.countP_map,Function.comp_def,swapSlot] using And.intro hf ha

private theorem fits_le {L Z} (h : Fits L Z) : Z.length ≤ L.length := by
  induction h with
  | nil => simp
  | skip a _ ih => simp; omega
  | take k opts t _ _ ih => simpa using ih

theorem fit_hits {L Z} (h : Fits L Z) (eq : Z.length = L.length) :
    ∀ a ∈ L, ∃ t ∈ a.2, (a.1,t) ∈ Z := by
  induction h with
  | nil => simp
  | skip a h ih =>
    have hle := fits_le h
    simp at eq
    omega
  | take j opts t ht hf ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨t,ht,List.mem_cons_self⟩
    · obtain ⟨v,hv,hz⟩ := ih (by simpa using eq) a ha
      exact ⟨v,hv,List.mem_cons_of_mem _ hz⟩

def seed : List Mask := aSeed 2 ++ fanoSeed
def slots : List Slot := slotFamily seed ALabels FLabels
def allParts (m w : Nat) : List (List Slot) :=
  (splitF slots w).flatMap fun P => splitA P (m - 4 - 2 - w)

def domains (L : List Slot) : Array (List Mask) := (L.map Prod.snd).toArray

theorem physical_part {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E) :
    ∃ P ∈ allParts m w, Coherent 4 H ∧ seed.Nodup ∧ seed ⊆ H ∧
      ∀ (d : Nat) opts, (domains P)[d]? = some opts → ∃ t ∈ opts,t ∈ H := by
  have hb : (seed ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨hsN,heN,hsE⟩ := List.nodup_append.mp hb
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hfit,hperm,hcnt⟩ := mixedFits heN he hs sep h.triples h.linear h.pureA h.pureF
  have cf : pCount Z true (fun _ => true) = w := (hcnt true).trans h.countF
  have ca : pCount Z false (fun _ => true) = m - 4 - 2 - w := (hcnt false).trans h.countA
  obtain ⟨F,hF,ff⟩ := fits_splitF hfit
  rw [cf] at hF
  change F ∈ splitF slots w at hF
  obtain ⟨P,hP,fit⟩ := fits_splitA ff
  rw [ca] at hP
  have ff := (splitF_shape hF).1
  obtain ⟨ac,fc⟩ := splitA_shape hP
  have z := count_partition Z
  have p := tag_partition P
  have len : Z.length = P.length := by omega
  refine ⟨P,List.mem_flatMap.mpr ⟨F,hF,hP⟩,
    coherent_of_semantics h.triples h.linear h.noFour h.residue,hsN,hs,?_⟩
  intro d opts hd
  have hm : opts ∈ P.map Prod.snd := by
    obtain ⟨i,hi⟩ := Array.getElem?_eq_some_iff.mp hd
    rw [← hi]; exact List.getElem_mem (l := P.map Prod.snd) (n := d) i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨t,ht,hZ⟩ := fit_hits fit len a ha
  exact ⟨t,ht,he (hperm.mem_iff.mp (List.mem_map.mpr ⟨(a.1,t),hZ,rfl⟩))⟩

theorem excluded_of_roster {m w : Nat}
    (hc : ∀ P ∈ allParts m w, ∃ plan fuel ix, FanoMRV.check 4 (domains P) plan fuel ix seed = true)
    {H E : List Mask} (h : FanoSemanticRow m 2 w H E) : False := by
  obtain ⟨P,hP,coh,nd,sh,hits⟩ := physical_part h
  obtain ⟨plan,fuel,ix,ok⟩ := hc P hP
  exact FanoMRV.impossible coh hits nd sh ok

#print axioms excluded_of_roster
end ShanDenseSearch.FanoU2TwoSided

namespace ShanDenseSearch.FanoU2TwoSided

def binCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => binCount n k + binCount n (k+1)

theorem splitF_length (L : List Slot) (w : Nat) :
    (splitF L w).length = binCount (L.countP Prod.fst) w := by
  induction L generalizing w with
  | nil => cases w <;> simp [splitF,binCount]
  | cons z Z ih =>
    obtain ⟨b,o⟩ := z
    cases b with
    | false => simpa [splitF] using ih w
    | true =>
      cases w with
      | zero => simpa [splitF,binCount] using ih 0
      | succ n => simp [splitF,binCount,ih]

theorem splitA_length (L : List Slot) (w : Nat) :
    (splitA L w).length = binCount (L.countP (fun a => !a.1)) w := by
  simp [splitA,splitF_length,List.countP_map,Function.comp_def,swapSlot]

private theorem flat_length {α β : Type} {L : List α} {f : α → List β} {n : Nat}
    (h : ∀ a ∈ L, (f a).length = n) : (L.flatMap f).length = L.length * n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hh := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,hh,hr,Nat.succ_mul]
    omega

theorem roster_count (m w : Nat) :
    (allParts m w).length = binCount 9 w * binCount 15 (m-4-2-w) := by
  unfold allParts
  rw [flat_length (n:=binCount 15 (m-4-2-w))]
  · rw [splitF_length]; rfl
  intro p hp
  rw [splitA_length,(splitF_shape hp).2]
  rfl

theorem next_eight_counts :
    (([24,25] : List Nat).flatMap fun m => [4,5,6,7].map fun w =>
      ((m,w), binCount 9 w * binCount 15 (m-4-2-w))) =
    [((24,4),1890),((24,5),13230),((24,6),38220),((24,7),49140),
     ((25,4),126),((25,5),1890),((25,6),8820),((25,7),16380)] := by decide +kernel

#print axioms roster_count
#print axioms next_eight_counts
end ShanDenseSearch.FanoU2TwoSided
