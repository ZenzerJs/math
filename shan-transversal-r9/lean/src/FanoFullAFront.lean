import GeneralFanoRename
import Fano2423Join
namespace ShanDenseSearch.FanoFullA
open ShanDenseSemantics ShanDenseSearch.Fano2423Orbit

private def seed2 := aSeed 2 ++ fanoSeed
private def slots2 := slotFamily seed2 ALabels FLabels
private theorem slotShape2 : aSlots slots2 = 15 := by decide +kernel
private theorem slotPair2 : fano2423APairs.all (fun p =>
    slots2.contains (false, FLabels.map (fun v => p ||| (1 <<< v)))) = true := by decide +kernel

theorem all_A_pairs_hit {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E) (ha : m-4-2-w=15)
    {p : Nat} (hp : p ∈ fano2423APairs) : ∃ v ∈ FLabels, p ||| (1 <<< v) ∈ E := by
  have hbase : (seed2 ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨_,heN,hsE⟩ := List.nodup_append.mp hbase
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed2 ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed2 := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hfit,hperm,hcnt⟩ := mixedFits heN he hs sep h.triples h.linear h.pureA h.pureF
  have hfull : pCount Z false (fun _ => true) = aSlots slots2 := by
    rw [hcnt false,h.countA,slotShape2]; exact ha
  have hm := List.all_eq_true.mp slotPair2 p hp
  have hslot : (false, FLabels.map (fun v => p ||| (1 <<< v))) ∈ slots2 := by simpa using hm
  obtain ⟨t,ht,htZ⟩ := fullA_slot_hit hfit hfull _ hslot
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact ⟨v,hv,hperm.mem_iff.mp (List.mem_map.mpr ⟨_,htZ,rfl⟩)⟩

private def seed0 := aSeed 2 ++ fanoSeed
private def slots0 := slotFamily seed0 ALabels FLabels
private theorem pool_order : fano2423FPool.Pairwise (· < ·) := by decide +kernel
private theorem pool_nodup : fano2423FPool.Nodup := by decide +kernel
private theorem pool_tag : slots0.all (fun s => s.2.all (fun t =>
    (fano2423FPool.contains t) == hasTwoOn FLabels t)) = true := by decide +kernel

theorem prefix_source {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E) (ha : m-4-2-w=15) :
    let F := fano2423FPrefix E
    F.length = w ∧ F.Pairwise (· < ·) ∧ F.Sublist fano2423FPool ∧
    (F ++ (aSeed 2 ++ fanoSeed)).Nodup ∧ (F ++ (aSeed 2 ++ fanoSeed)) ⊆ H ∧
    Coherent 4 H ∧ (∀ (d : Nat) opts, fano2423ADomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) := by
  dsimp only
  have hbase : (seed0 ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨hsN,heN,hsE⟩ := List.nodup_append.mp hbase
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed0 ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed0 := fun t htE htS => hsE _ htS _ htE rfl
  have hm (t : Mask) (ht : t ∈ E) : fano2423FPool.contains t = hasTwoOn FLabels t := by
    have htH := he ht
    obtain ⟨s,hS,hts⟩ := mixed_slot_coverage AFLabels_cover hs h.linear htH (h.triples t htH) (sep t ht)
        (h.pureA t htH) (h.pureF t htH)
    have yes := List.all_eq_true.mp (List.all_eq_true.mp pool_tag s hS) t hts
    simpa using yes
  have hp : (fano2423FPrefix E).Perm (E.filter (hasTwoOn FLabels)) := by
    apply (List.perm_ext_iff_of_nodup (pool_nodup.filter _) (heN.filter _)).mpr
    intro t
    simp only [List.mem_filter,List.contains_iff_mem]
    constructor
    · rintro ⟨ht,he'⟩
      exact ⟨he',(hm t he').symm.trans (List.contains_iff_mem.mpr ht)⟩
    · rintro ⟨he',ht⟩
      exact ⟨List.contains_iff_mem.mp ((hm t he').trans ht),he'⟩
  have hfsub : fano2423FPrefix E ⊆ E := fun t ht => (List.mem_filter.mp (hp.mem_iff.mp ht)).1
  have hlen : (fano2423FPrefix E).length = w := by
    rw [hp.length_eq, ← List.countP_eq_length_filter]
    simpa using h.countF
  refine ⟨hlen,pool_order.sublist (List.filter_sublist),List.filter_sublist,?_,?_,
    coherent_of_semantics h.triples h.linear h.noFour h.residue,?_⟩
  · exact List.nodup_append.mpr ⟨pool_nodup.filter _,hsN,fun t ht s hs' eq => sep t (hfsub ht) (eq ▸ hs')⟩
  · intro t ht
    rcases List.mem_append.mp ht with a|b
    · exact he (hfsub a)
    · exact hs b
  · intro d opts hd
    have hmem := List.mem_of_getElem? hd
    obtain ⟨p,pIn,rfl⟩ := List.mem_map.mp hmem
    obtain ⟨v,hv,hE⟩ := all_A_pairs_hit h ha pIn
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,he hE⟩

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

theorem ordered_prefix {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E) (ha : m-4-2-w=15) (hw : 3 ≤ w) :
    ∃ p q r F, (p,q,r) ∈ orbitRoots ∧ F ∈ prefixes p q r ∧
      (F ++ seed).Nodup ∧ (F ++ seed) ⊆ H := by
  obtain ⟨len0,_,fsub0,hnd0,hsub0,coh,_⟩ := prefix_source h ha
  let F := (fano2423FPrefix E).take 3
  have tb : F.Sublist (fano2423FPrefix E) := List.take_sublist ..
  have fsub := tb.trans fsub0
  have ts : (F ++ seed).Sublist (fano2423FPrefix E ++ seed) := tb.append_right _
  have hnd := ts.nodup hnd0
  have hsub : (F ++ seed) ⊆ H := ts.subset.trans hsub0
  have len : F.length = 3 := by simp [F,len0,Nat.min_eq_left hw]
  clear_value F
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
theorem generic_excluded (certificate : Certified representatives.toList)
    (cover : OrbitCover) {m w : Nat} {H E F : List Mask} {p q r : Mask}
    (h : FanoSemanticRow m 2 w H E) (ha : m-4-2-w=15)
    (hp : (p,q,r) ∈ chooseThree pairAxes) (hF : F ∈ prefixes p q r) (sub : F ⊆ H) : False := by
  obtain ⟨n,rep,hi,hs,hside,hseed,hperm⟩ := cover hp hF
  let f := decode n
  let g := renameMask f
  have rh : FanoSemanticRow m 2 w (H.map g) (E.map g) := h.renameRow f hi hs hside hseed
  have coh := coherent_of_semantics rh.triples rh.linear rh.noFour rh.residue
  have hits : Hits (H.map g) := by
    obtain ⟨_,_,_,_,_,_,hh⟩ := prefix_source rh ha
    intro d opts hd
    rw [domains_equal] at hd
    exact hh d opts (by simpa using hd)
  have hF' : (F.map g) ⊆ (H.map g) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨t,sub ht,rfl⟩
  have hSeed : seed ⊆ H.map g := fun e he => rh.perm.mem_iff.mp (List.mem_append_left _ he)
  have both : ((F.map g) ++ seed) ⊆ H.map g := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hF' hx
    · exact hSeed hx
  exact numeric_excludes (by simpa using length_of_prefix hF) hperm coh hits both certificate

theorem fano_fullA_front {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (ha : m-4-2-w=15) (hw : 3 ≤ w) (certificate : Certified representatives.toList)
    (cover : OrbitCover) : False := by
  obtain ⟨p,q,r,F,hroot,hprefix,_,hsub⟩ := ordered_prefix h ha hw
  rw [← orbitRoots_complete] at hroot
  exact generic_excluded certificate cover h ha hroot hprefix (fun t ht => hsub (List.mem_append_left _ ht))
#print axioms fano_fullA_front
end ShanDenseSearch.FanoFullA
