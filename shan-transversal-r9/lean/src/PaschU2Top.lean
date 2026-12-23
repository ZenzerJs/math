import PaschGroupLeft
import PaschGroupRight
namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch

def PaschCompletion (H D E : List Mask) : Prop :=
  H.Nodup ∧ (∀ t ∈ H, triple t) ∧ Linear H ∧ ¬HasFour H ∧
  RemainderBound 4 H ∧ MinDegree H ∧ (paschPartialSeed D ++ E).Perm H ∧
  (∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschA) → t ∈ paschPartialSeed D) ∧
  (∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschF) → t ∈ paschPartialSeed D)
theorem PaschCompletion.fits {H D E : List Mask} (h : PaschCompletion H D E) :
    ∃ Z, Fits (paschSlots D) Z ∧ (Z.map Prod.snd).Perm E ∧
      ∀ b : Bool, pCount Z b (fun _ => true) = E.countP (fun t => hasTwoOn paschF t == b) := by
  obtain ⟨hn,htr,hlin,_,_,_,hp,hA,hF⟩ := h
  have hN := hp.symm.nodup hn
  obtain ⟨_,hEN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hEN
    (fun t ht => hp.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hp.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin hA hF
  exact ⟨Z,hFit,hPerm,hCounts⟩
private theorem restCap :
  sCount ((paschSlots []).map fun (k,o) =>
    (k,o.filter (admissible 4 (paschPartialSeed [])))) false inRest = 9 := by decide +kernel

theorem actual_A_bound {H E : List Mask} (h : PaschCompletion H [] E) :
    E.countP (fun t => hasTwoOn paschF t == false) ≤ 17 := by
  obtain ⟨Z,hFit,hPerm,hCount⟩ := h.fits
  obtain ⟨hn,htr,hl,hno,hcap,_,hp,_,_⟩ := h
  have coh := coherent_of_semantics htr hl hno hcap
  have perm := (hPerm.append_left (paschPartialSeed [])).trans hp
  have hm : ∀ e ∈ paschPartialSeed [] ++ Z.map Prod.snd, e ∈ H := fun _ he => perm.mem_iff.mp he
  have nod := perm.symm.nodup hn
  have hL := Nat.le_trans (maxBlock_sound coh inLeft hFit _ hm nod) groupLeft_bound
  have hR := Nat.le_trans (maxBlock_sound coh inRight hFit _ hm nod) groupRight_bound
  have filt := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full coh hm nod (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hRest := fits_count filt false inRest
  rw [restCap] at hRest
  have hc := pCount_three_cover Z
  rw [← hCount false]
  omega

theorem profile25_u2_w0 {H D E : List Mask} (h : PaschCompletion H D E)
    (hd : D.length = 0) (hv : E.countP (fun t => hasTwoOn paschF t == false) = 19) :
    False := by
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr hd
  have hb := actual_A_bound h
  omega

#print axioms actual_A_bound
#print axioms profile25_u2_w0
end ShanDenseSemantics.Pasch25U2W0Audit
