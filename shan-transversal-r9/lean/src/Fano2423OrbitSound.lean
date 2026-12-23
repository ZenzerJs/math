import Fano2423OrbitHelper
namespace ShanDenseSearch.Fano2423Orbit
open ShanDenseSemantics

private theorem zip_sound {X Y : Type} {l : List X} {r : List Y}
    {test : X → Y → Bool}
    (len : l.length = r.length) (all : (List.zipWith test l r).all id = true)
    {x : X} (hx : x ∈ l) : ∃ y ∈ r, test x y = true := by
  induction l generalizing r with
  | nil => simp at hx
  | cons a as ih =>
    cases r with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zipWith, List.all_cons, id, Bool.and_eq_true] at all
      rcases List.mem_cons.mp hx with eq | hx
      · subst x
        exact ⟨b,List.mem_cons_self,all.1⟩
      · obtain ⟨y,hy,hval⟩ := ih len all.2 hx
        exact ⟨y,List.mem_cons_of_mem _ hy,hval⟩

theorem validMap_sound {n : Nat} (hn : validMap n = true) :
    Function.Injective (decode n) ∧ Function.Surjective (decode n) ∧
      (∀ i, (decode n i).val < 7 ↔ i.val < 7) ∧
      ((seed.map (renameMask (decode n))).Perm seed) := by
  unfold validMap at hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨⟨nd, sides⟩, p⟩ := hn
  let L := (List.finRange 14).map (decode n)
  have nd' : L.Nodup := by simpa [L] using nd
  have hinj : Function.Injective (decode n) := by
    intro a b eq
    have ha : a.val < L.length := by simp [L]
    have hb : b.val < L.length := by simp [L]
    have heq : L[a.val] = L[b.val] := by
      simpa [L, List.getElem_map, Fin.eta] using eq
    exact Fin.ext (List.Nodup.getElem_inj nd' |>.mp heq)
  have hsurj : Function.Surjective (decode n) := by
    intro b
    classical
    by_cases he : ∃ a, decode n a = b
    · exact he
    apply False.elim
    have nmem : b ∉ L := by
      intro hb
      obtain ⟨a,_,heeq⟩ := List.mem_map.mp hb
      exact he ⟨a, heeq⟩
    have snd : (b :: L).Nodup := List.nodup_cons.mpr ⟨nmem,nd'⟩
    have subset : (b :: L) ⊆ List.finRange 14 := fun a _ => List.mem_finRange a
    have bound := snd.length_le_of_subset subset
    simp [L] at bound
  refine ⟨hinj, hsurj, ?_, List.isPerm_iff.mp p⟩
  intro i
  have h := List.all_eq_true.mp sides i (List.mem_finRange i)
  simpa using h

theorem checkRow_sound {p q r : Mask} {ws : List (Nat × Nat)} {F : List Mask}
    (verified : checkRow p q r ws = true) (hF : F ∈ prefixes p q r) :
    ∃ n rep : Nat, Function.Injective (decode n) ∧ Function.Surjective (decode n) ∧
      (∀ i, (decode n i).val < 7 ↔ i.val < 7) ∧
      ((seed.map (renameMask (decode n))).Perm seed) ∧
      ((F.map (renameMask (decode n))).Perm (representatives[rep]?.getD [])) := by
  unfold checkRow at verified
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨⟨n,rep⟩,_,hw⟩ := zip_sound (by simpa using len) all hF
  obtain ⟨hn,hrep⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hi,hs,hside,hseed⟩ := validMap_sound hn
  exact ⟨n,rep,hi,hs,hside,hseed,List.isPerm_iff.mp hrep⟩
#print axioms checkRow_sound
end ShanDenseSearch.Fano2423Orbit
