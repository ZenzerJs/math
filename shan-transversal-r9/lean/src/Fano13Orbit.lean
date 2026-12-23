import Fano13MV0
import Fano13MV6
import Fano13MV12
import Fano13MV18
import Fano13MV24
import Fano13MV30
import Fano13MV36
import Fano13MV42
import Fano13MV48
import Fano13WT0
import Fano13WT12
import Fano13WT24
import Fano13WT36
import Fano13WT48
import Fano13WT60
import Fano13WT72
import Fano13WT84
import Fano13WT96
import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
theorem moves_pass : aMaps.toList.all (fun p => moveOK p && fixOK fAxes p) = true := by
  change (mv0 ++ mv6 ++ mv12 ++ mv18 ++ mv24 ++ mv30 ++ mv36 ++ mv42 ++ mv48).all _ = true
  simp only [List.all_append,move0,move6,move12,move18,move24,move30,move36,move42,move48,Bool.and_self]

private theorem zip_eq {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    List.zipWith f xs ys = (List.zip xs ys).map (fun p => f p.1 p.2) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a l ih =>
    cases ys with
    | nil => rfl
    | cons b r =>
      change f a b :: List.zipWith f l r =
        f a b :: (List.zip l r).map (fun p => f p.1 p.2)
      rw [ih]

theorem witnesses_pass :
    (List.zipWith (witness aMaps aReps aAxes) (choose 13 aAxes) aWitness).all id = true := by
  rw [zip_eq,List.all_map]
  change (wt0 ++ wt12 ++ wt24 ++ wt36 ++ wt48 ++ wt60 ++ wt72 ++ wt84 ++ wt96).all _ = true
  simp only [List.all_append,Function.comp_def,id_eq,with0,with12,with24,with36,with48,with60,with72,with84,with96,Bool.and_self]

theorem aCheck : check aMaps aReps aAxes fAxes 13 aWitness = true := by
  unfold check
  dsimp only
  rw [moves_pass,witnesses_pass]
  decide +kernel

theorem canonical_subset {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=13) (hw : 5 ≤ w) :
    ∃ R ∈ fReps, ∃ S ∈ aReps, ∃ G : List Mask,
      Coherent 4 G ∧ seed.Nodup ∧ seed ⊆ G ∧ Hits R S G := by
  obtain ⟨B,hB,A,hA,hit⟩ := physical_chosen h ha hw
  have bsub := (choose_spec.mp hB).1.subset
  have asub := (choose_spec.mp hA).1.subset
  obtain ⟨n,R,hR,no,fix,hp⟩ := orbit_transport fCheck hB
  have ap : (A.map (ren n)).Perm A := by rw [map_fixed fix asub]
  obtain ⟨h1,fit1⟩ := row_transport h no bsub asub hp ap hit
  have rsub : R ⊆ fAxes := by
    have cover : fReps.all (fun rs => rs.all fAxes.contains) = true := by decide +kernel
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp cover R hR) v hv)
  obtain ⟨q,S,hS,qo,qfix,qp⟩ := orbit_transport aCheck hA
  have rp : (R.map (ren q)).Perm R := by rw [map_fixed qfix rsub]
  obtain ⟨h2,fit2⟩ := row_transport h1 qo rsub asub rp qp fit1
  exact ⟨R,hR,S,hS,_,coherent_of_semantics h2.triples h2.linear h2.noFour h2.residue,
    by decide,fun t ht => h2.perm.mem_iff.mp (List.mem_append_left _ ht),fit2⟩

def block (B A : List Mask) : Array (List Mask) := (B.map optsF ++ A.map optsA).toArray

theorem block_hits {R S H : List Mask} (h : Hits R S H) :
    ∀ (n : Nat) opts, (block R S)[n]? = some opts → ∃ t ∈ opts, t ∈ H := by
  intro n opts ht
  have ht' : (R.map optsF ++ S.map optsA)[n]? = some opts := by simpa [block] using ht
  rcases List.mem_append.mp (List.mem_of_getElem? ht') with hf|ha
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    exact h.1 _ hr
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact h.2 _ hr

def CommonNumeric : Prop :=
  ∀ R ∈ fReps, ∀ S ∈ aReps, ∃ plan fuel ix, FanoMRV.check 4 (block R S) plan fuel ix seed = true

theorem common_numeric_excludes (hc : CommonNumeric) {m w : Nat} {H E : List Mask}
    (h : FanoSemanticRow m 2 w H E) (ha : m-4-2-w=13) (hw : 5 ≤ w) : False := by
  obtain ⟨R,hR,S,hS,G,coh,nd,sub,hits⟩ := canonical_subset h ha hw
  obtain ⟨plan,fuel,ix,ok⟩ := hc R hR S hS
  exact FanoMRV.impossible coh (block_hits hits) nd sub ok

theorem both_rows (hc : CommonNumeric) :
    (∀ {H E : List Mask}, FanoSemanticRow 24 2 5 H E → False) ∧
    (∀ {H E : List Mask}, FanoSemanticRow 25 2 6 H E → False) :=
  ⟨fun h => common_numeric_excludes hc h (by decide) (by decide),
    fun h => common_numeric_excludes hc h (by decide) (by decide)⟩

theorem exact_roster_counts : (choose 5 fAxes).length = 126 ∧ (choose 6 fAxes).length = 84 ∧
    (choose 13 aAxes).length = 105 ∧ fReps.length = 24 ∧ aReps.length = 6 := by decide +kernel

#print axioms canonical_subset
#print axioms both_rows
end ShanDenseSearch.Fano13
