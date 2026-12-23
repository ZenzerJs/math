import Fano2423PrefixSource
import Fano2423OrbitRoots
namespace ShanDenseSearch.Fano2423Orbit
open ShanDenseSemantics
private def keyF (t : Nat) := t &&& 16256
private theorem axes_correct : fano2423FPool.all (fun t =>
    pairAxes.contains (keyF t) && (choices (keyF t)).contains t) = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem keys_correct : fano2423FPool.all (fun a => fano2423FPool.all (fun b =>
    !(linearPair a b) || keyF a != keyF b)) = true := by decide +kernel
private theorem pair_order {p q : Mask} (ne : p ≠ q) {L : List Mask} (hp : p∈L) (hq : q∈L) :
    (p,q) ∈ chooseOrderedPairs L ∨ (q,p) ∈ chooseOrderedPairs L := by
  induction L with
  | nil => simp at hp
  | cons a l ih =>
    rw [chooseOrderedPairs]
    rcases (List.mem_cons.mp hp) with rfl|pt
    · exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨q, (List.mem_cons.mp hq).resolve_left ne.symm, rfl⟩))
    rcases (List.mem_cons.mp hq) with rfl|qt
    · exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨p,pt,rfl⟩))
    rcases ih pt qt with u|v
    · exact .inl (List.mem_append_right _ u)
    · exact .inr (List.mem_append_right _ v)

private def anyOrder (p q r : Mask) (ts : List (Mask × Mask × Mask)) : Prop :=
    (p,q,r)∈ts ∨ (p,r,q)∈ts ∨ (q,p,r)∈ts ∨ (q,r,p)∈ts ∨ (r,p,q)∈ts ∨ (r,q,p)∈ts

private theorem triple_order {p q r : Mask} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    {L : List Mask} (hp : p∈L) (hq : q∈L) (hr : r∈L) : anyOrder p q r (chooseThree L) := by
  induction L with
  | nil => simp at hp
  | cons a l ih =>
    rw [chooseThree]
    have front {x y : Mask} (m : (x,y) ∈ chooseOrderedPairs l) :
        (a,x,y) ∈ ((chooseOrderedPairs l).map (fun (q,r) => (a,q,r))) ++ chooseThree l :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(x,y),m,rfl⟩)
    rcases List.mem_cons.mp hp with rfl|pt
    · rcases pair_order qr ((List.mem_cons.mp hq).resolve_left pq.symm)
          ((List.mem_cons.mp hr).resolve_left pr.symm) with v|v
      · exact .inl (front v)
      · exact .inr (.inl (front v))
    rcases List.mem_cons.mp hq with rfl|qt
    · rcases pair_order pr pt ((List.mem_cons.mp hr).resolve_left qr.symm) with v|v
      · exact .inr (.inr (.inl (front v)))
      · exact .inr (.inr (.inr (.inl (front v))))
    rcases List.mem_cons.mp hr with rfl|rt
    · rcases pair_order pq pt qt with v|v
      · exact .inr (.inr (.inr (.inr (.inl (front v)))))
      · exact .inr (.inr (.inr (.inr (.inr (front v)))))
    have old := ih pt qt rt
    unfold anyOrder at old ⊢
    simp only [List.mem_append]; grind
private theorem key_different {a b : Nat} (ha : a ∈ fano2423FPool)
    (hb : b ∈ fano2423FPool) (lin : linearPair a b = true) : keyF a ≠ keyF b := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp keys_correct a ha) b hb
  simpa [lin] using hc
private theorem key_props {t : Nat} (ht : t ∈ fano2423FPool) :
    keyF t ∈ pairAxes ∧ t ∈ choices (keyF t) := by
  have hc := List.all_eq_true.mp axes_correct t ht
  simpa using hc

private theorem perm_triple {a b c x y z : Nat} (hnd : [a,b,c].Nodup)
    (hnd' : [x,y,z].Nodup) (he : ∀ t, t∈[x,y,z] ↔ t∈[a,b,c]) :
    [x,y,z].Perm [a,b,c] := (List.perm_ext_iff_of_nodup hnd' hnd).mpr he

theorem fano2423_ordered_prefix {H E : List Mask} (h : FanoSemanticRow 24 2 3 H E) :
    ∃ p q r F, (p,q,r) ∈ orbitRoots ∧ F ∈ prefixes p q r ∧
      (F ++ seed).Nodup ∧ (F ++ seed) ⊆ H := by
  obtain ⟨len,_,fsub,hnd,hsub,coh,_⟩ := fano2423_prefix_source h
  generalize eqF : fano2423FPrefix E = F at len fsub hnd hsub
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, F = [a,b,c] := ⟨_,_,_,List.eq_getElem_of_length_eq_three F len⟩
  have nd : [a,b,c].Nodup := (List.nodup_append.mp hnd).1
  have mH {x : Nat} (hx : x∈[a,b,c]) : x ∈ H := hsub (List.mem_append_left _ hx)
  have diff {a' b' : Nat} (hx : a'∈[a,b,c]) (hy : b'∈[a,b,c]) (hne : a' ≠ b') :
      keyF a' ≠ keyF b' :=
    key_different (fsub.subset hx) (fsub.subset hy)
      ((linearPairB_eq_true (h.triples a' (mH hx)).1).mpr (h.linear a' (mH hx) b' (mH hy) hne))
  have ma : a ∈ [a,b,c] := by simp
  have mb : b ∈ [a,b,c] := by simp
  have mc : c ∈ [a,b,c] := by simp
  have nd' := nd
  simp only [List.nodup_cons,List.mem_cons,not_or,List.not_mem_nil,List.nodup_nil,
    not_false_eq_true,and_self,and_true] at nd'
  obtain ⟨⟨hab,hac⟩,hbc⟩ := nd'
  have dab := diff ma mb hab
  have dac := diff ma mc hac
  have dbc := diff mb mc hbc
  have origins := triple_order dab dac dbc (key_props (fsub.subset ma)).1 (key_props (fsub.subset mb)).1
    (key_props (fsub.subset mc)).1
  rw [orbitRoots_complete] at origins
  unfold anyOrder at origins
  have make {x y z : Nat} (pm : [x,y,z].Perm [a,b,c])
      (ok : (keyF x,keyF y,keyF z) ∈ orbitRoots) :
      ∃ p q r F, (p,q,r) ∈ orbitRoots ∧ F ∈ prefixes p q r ∧
        (F ++ seed).Nodup ∧ (F ++ seed) ⊆ H := by
    have pm' := pm.append_right seed
    have nn := pm'.symm.nodup hnd
    have sub : ([x,y,z] ++ seed) ⊆ H := fun s hs => hsub (pm'.mem_iff.mp hs)
    have axes {s : Nat} (hs : s∈[x,y,z]) := (key_props (fsub.subset (pm.mem_iff.mp hs))).2
    have rev := (List.reverse_perm (l:=[x,y,z])).append_right seed
    have nnr : (z::y::x::seed).Nodup := rev.symm.nodup nn
    have sr : (z::y::x::seed) ⊆ H := fun s hs => sub (rev.mem_iff.mp hs)
    have az := coh _ _ nnr sr
    have ay := coh _ _ nnr.tail (fun s hs => sr (List.mem_cons_of_mem _ hs))
    have ax := coh _ _ nnr.tail.tail (fun s hs => sr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
    refine ⟨_,_,_,[x,y,z],ok,?_,nn,sub⟩
    unfold prefixes
    apply List.mem_flatMap.mpr
    refine ⟨x,axes (s:=x) (by simp),?_⟩
    simp only [ax,Bool.not_true,Bool.false_eq_true,ite_false]
    apply List.mem_flatMap.mpr
    refine ⟨y,axes (s:=y) (by simp),?_⟩
    simp only [ay,Bool.not_true,Bool.false_eq_true,ite_false]
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨axes (s:=z) (by simp),az⟩,rfl⟩
  rcases origins with k|k|k|k|k|k
  all_goals
    apply make _ k
    apply perm_triple nd
    · simp [List.nodup_cons,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
    · intro t; simp <;> grind
#print axioms fano2423_ordered_prefix
end ShanDenseSearch.Fano2423Orbit
