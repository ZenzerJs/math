import BBDense14U2Adapter

namespace ShanDenseSemantics.Pasch25U2W0Audit.Outside
open ShanDenseSearch

def indic (a : Bool) : Nat := if a then 1 else 0
def localOK (k : Bool) (t : Mask) : Prop :=
  indic (t.testBit 6) + indic (t.testBit 7) =
    indic (k == false && inLeft t) + indic (k == false && inRight t) ∧
  indic (k == false) = indic (k == false && inLeft t) + indic (k == false && inRight t) +
    indic (k == false && inRest t)

instance (k : Bool) (t : Mask) : Decidable (localOK k t) := by
  unfold localOK; infer_instance

def filtered := (paschSlots []).map fun (k,o) =>
  (k,o.filter (admissible 4 (paschPartialSeed [])))

theorem exactStock : filtered.all (fun s => s.2.all (fun t => decide (localOK s.1 t))) = true := by
  decide +kernel

private theorem sum_local (Z : List (Bool × Mask)) (h : ∀ z ∈ Z, localOK z.1 z.2) :
    (Z.map Prod.snd).countP (fun t => t.testBit 6) +
      (Z.map Prod.snd).countP (fun t => t.testBit 7) = pCount Z false inLeft + pCount Z false inRight ∧
    pCount Z false (fun _ => true) =
      pCount Z false inLeft + pCount Z false inRight + pCount Z false inRest := by
  induction Z with
  | nil => exact ⟨rfl,rfl⟩
  | cons z Z ih =>
    obtain ⟨e1,e2⟩ := h z (by simp)
    obtain ⟨u,v⟩ := ih (fun _ hz => h _ (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, pCount, List.countP_cons, Bool.and_true] at *
    unfold indic at e1 e2
    constructor <;> omega

theorem outsideCounts {H : List Mask} {Z : List (Bool × Mask)}
    (hFit : Fits (paschSlots []) Z)
    (hPerm : (paschPartialSeed [] ++ Z.map Prod.snd).Perm H)
    (hn : H.Nodup) (hdeg : MinDegree H) (hc : Coherent 4 H) :
    pCount Z false inLeft = 4 ∧ pCount Z false inRight = 4 ∧
    H.countP (fun t => t.testBit 6) = 4 ∧ H.countP (fun t => t.testBit 7) = 4 ∧
    pCount Z false (fun _ => true) = 8 + pCount Z false inRest := by
  have hm : ∀ t ∈ paschPartialSeed [] ++ Z.map Prod.snd, t ∈ H :=
    fun _ ht => hPerm.mem_iff.mp ht
  have nd := hPerm.symm.nodup hn
  have hL := Nat.le_trans (maxBlock_sound hc inLeft hFit _ hm nd) groupLeft_bound
  have hR := Nat.le_trans (maxBlock_sound hc inRight hFit _ hm nd) groupRight_bound
  have hFilter : Fits filtered Z := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full hc hm nd (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hp := hFilter.tag_property (P := localOK)
    (fun s hs t ht => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp exactStock s hs) t ht))
  obtain ⟨eq1,eq2⟩ := sum_local Z hp
  have s6 : (paschPartialSeed []).countP (fun t => t.testBit 6) = 0 := by decide +kernel
  have s7 : (paschPartialSeed []).countP (fun t => t.testBit 7) = 0 := by decide +kernel
  have q6 := hPerm.countP_eq (fun t => t.testBit 6)
  have q7 := hPerm.countP_eq (fun t => t.testBit 7)
  rw [List.countP_append,s6,Nat.zero_add] at q6
  rw [List.countP_append,s7,Nat.zero_add] at q7
  have d6 : 4 ≤ H.countP (fun t => t.testBit 6) := by
    rw [List.countP_eq_length_filter]; exact hdeg (6 : Label)
  have d7 : 4 ≤ H.countP (fun t => t.testBit 7) := by
    rw [List.countP_eq_length_filter]; exact hdeg (7 : Label)
  omega

theorem bb_u2_outside_counts {m w v : Nat} {H D E : List Mask} (h : BBPhysical m 2 w v H D E) :
    ∃ Z, Fits (paschSlots []) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z false inLeft = 4 ∧ pCount Z false inRight = 4 ∧
      H.countP (fun t => t.testBit 6) = 4 ∧ H.countP (fun t => t.testBit 7) = 4 ∧
      v = 8 + pCount Z false inRest := by
  have hd := h.pureCount
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
  have hp : PaschCompletion H [] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,hFit,hperm,hcnt⟩ := hp.fits
  obtain ⟨hl,hr,h6,h7,hv⟩ := outsideCounts hFit ((hperm.append_left _).trans h.perm)
    h.nodup h.deg (coherent_of_semantics h.triples h.linear h.noFour h.residue)
  exact ⟨Z,hFit,hperm,hl,hr,h6,h7,h.countA.symm.trans ((hcnt false).symm.trans hv)⟩

#print axioms bb_u2_outside_counts
end ShanDenseSemantics.Pasch25U2W0Audit.Outside
