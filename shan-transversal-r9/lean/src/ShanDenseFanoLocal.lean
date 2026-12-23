import ShanDenseTriangleCorrections

namespace ShanDenseSemantics
namespace FanoLocal

abbrev Vertex := Fin 5
abbrev Edge := Fin 10

def endpoints : Edge → Vertex × Vertex
  | ⟨0,_⟩ => (0,1)
  | ⟨1,_⟩ => (0,2)
  | ⟨2,_⟩ => (0,3)
  | ⟨3,_⟩ => (0,4)
  | ⟨4,_⟩ => (1,2)
  | ⟨5,_⟩ => (1,3)
  | ⟨6,_⟩ => (1,4)
  | ⟨7,_⟩ => (2,3)
  | ⟨8,_⟩ => (2,4)
  | _ => (3,4)

def incident (v : Vertex) (e : Edge) : Bool :=
  v == (endpoints e).1 || v == (endpoints e).2

def meet (e f : Edge) : Bool :=
  incident (endpoints e).1 f || incident (endpoints e).2 f

def starSize (A : List Edge) (v : Vertex) : Nat :=
  A.countP (incident v)

def allowed (A : List Edge) : List Edge :=
  (List.finRange 10).filter (fun e => !(A.contains e) && A.all (meet e))

def isolatedB (A : List Edge) : Bool :=
  (List.finRange 5).any (fun v => starSize A v == 0)

def localGood (A : List Edge) : Bool :=
  if A.length < 2 || !(List.finRange 5).all (fun v => starSize A v ≤ 2) then true
  else decide ((A ++ allowed A).length ≤ 6) &&
    ((A ++ allowed A).length != 6 || isolatedB (A ++ allowed A))

def rawSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let R := rawSubsets xs; R ++ R.map (List.cons x)

theorem mem_rawSubsets_of_sublist {α : Type} {A B : List α} (h : A.Sublist B) :
    A ∈ rawSubsets B := by
  induction h with
  | slnil => simp [rawSubsets]
  | cons x _ ih => exact List.mem_append_left _ ih
  | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem local_1024 : ((rawSubsets (List.finRange 10)).all localGood) = true := by
  decide +kernel

#print axioms local_1024
end FanoLocal
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoLocal

theorem local_restriction {A G : List Edge} (hnA : A.Nodup) (hnG : G.Nodup)
    (hA : 2 ≤ A.length) (hDeg : ∀ v, starSize A v ≤ 2)
    (hMeet : ∀ e ∈ G, e ∉ A → ∀ f ∈ A, meet e f = true) :
    G.length ≤ 6 ∧ (G.length = 6 → ∃ v : Vertex, ∀ e ∈ G, incident v e = false) := by
  let A' := (List.finRange 10).filter (fun e => A.contains e)
  let Z := A' ++ allowed A'
  have hp : A'.Perm A := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 10).filter _) hnA).mpr
    intro e
    simp [List.mem_finRange]
  have hA' : 2 ≤ A'.length := hp.length_eq ▸ hA
  have hsub : G ⊆ Z := by
    intro e he
    by_cases hem : e ∈ A'
    · exact List.mem_append_left _ hem
    · apply List.mem_append_right
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange e,?_⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,List.all_eq_true.mpr ?_⟩
      · simpa using hem
      · intro f hf
        exact hMeet e he (fun hi => hem (hp.mem_iff.mpr hi)) f (hp.mem_iff.mp hf)
  have hGZ := hnG.length_le_of_subset hsub
  have hAin : A' ∈ rawSubsets (List.finRange 10) := mem_rawSubsets_of_sublist List.filter_sublist
  have hcert := List.all_eq_true.mp local_1024 A' hAin
  have hdegreeCheck : (List.finRange 5).all (fun v => starSize A' v ≤ 2) = true := by
    apply List.all_eq_true.mpr
    intro v _
    unfold starSize
    rw [hp.countP_eq]
    exact decide_eq_true (hDeg v)
  have hnot : ¬ A'.length < 2 := Nat.not_lt_of_ge hA'
  have hcert' : decide (Z.length ≤ 6) && (Z.length != 6 || isolatedB Z) = true := by
    simpa [localGood,Z,hnot,hdegreeCheck] using hcert
  have hZ := of_decide_eq_true (Bool.and_eq_true_iff.mp hcert').1
  refine ⟨by omega,?_⟩
  intro hG
  have hZZ : Z.length = 6 := by omega
  have hiso : isolatedB Z = true := by simpa [hZZ] using (Bool.and_eq_true_iff.mp hcert').2
  obtain ⟨v,_,hv⟩ := List.any_eq_true.mp hiso
  refine ⟨v,fun e he => ?_⟩
  have hv' : Z.countP (incident v) = 0 := by simpa [starSize] using hv
  cases hic : incident v e with
  | false => rfl
  | true =>
      have hmem : e ∈ Z.filter (incident v) := List.mem_filter.mpr ⟨hsub he,hic⟩
      have hpos := List.length_pos_of_mem hmem
      rw [← List.countP_eq_length_filter] at hpos
      omega

#print axioms local_restriction
end FanoLocal
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoLocal

theorem restricted_three_group_remainder {α : Type} [DecidableEq α]
    {G : List Edge} {groups : List α} (hNG : G.Nodup) (hK : groups.length ≤ 3)
    (g : Edge → α) (hcolor : ∀ e ∈ G, g e ∈ groups)
    (hDegree : ∀ k v, starSize (G.filter (fun a => decide (g a = k))) v ≤ 2)
    (hCross : ∀ e ∈ G, ∀ f ∈ G, g e ≠ g f → meet e f = true) :
    G.length ≤ 6 ∧ (G.length = 6 → ∃ v : Vertex, ∀ e ∈ G, incident v e = false) := by
  by_cases h : ∃ e ∈ G, ∃ f ∈ G, e ≠ f ∧ g e = g f
  · obtain ⟨e,he,f,hf,hnef,hef⟩ := h
    let A := G.filter (fun a => decide (g a = g e))
    have hA (a : Edge) : a ∈ A ↔ a ∈ G ∧ g a = g e := by simp [A]
    have hPair : [e,f] ⊆ A := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact (hA _).mpr ⟨he,rfl⟩
      · exact (hA _).mpr ⟨hf,hef.symm⟩
    have hPairN : [e,f].Nodup := by simp [hnef]
    have hLen : 2 ≤ A.length := hPairN.length_le_of_subset hPair
    apply local_restriction (hNG.filter _) hNG hLen (hDegree (g e))
    intro a ha hn b hb
    have hh := (hA b).mp hb
    apply hCross a ha b hh.1
    intro heq
    exact hn ((hA a).mpr ⟨ha,heq.trans hh.2⟩)
  · have hmAux (L : List Edge) (hn : L.Nodup) (hLG : L ⊆ G) : (L.map g).Nodup := by
      induction L with
      | nil => simp
      | cons x L ih =>
          obtain ⟨hx,hLn⟩ := List.nodup_cons.mp hn
          apply List.nodup_cons.mpr
          refine ⟨?_,ih hLn (fun y hy => hLG (List.mem_cons_of_mem _ hy))⟩
          intro hmem
          obtain ⟨y,hy,heq⟩ := List.mem_map.mp hmem
          have hne : y ≠ x := fun he => hx (he ▸ hy)
          exact h ⟨y,hLG (List.mem_cons_of_mem _ hy),x,hLG (by simp),hne,heq⟩
    have hm := hmAux G hNG (fun _ => id)
    have hsub : G.map g ⊆ groups := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
      exact hcolor e he
    have hle := hm.length_le_of_subset hsub
    rw [List.length_map] at hle
    exact ⟨by omega,fun hG => False.elim (by omega)⟩

#print axioms restricted_three_group_remainder
end FanoLocal
end ShanDenseSemantics
