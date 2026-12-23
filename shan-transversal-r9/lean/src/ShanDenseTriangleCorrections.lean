import ShanDenseCrossEnergy

namespace ShanDenseSemantics

abbrev LabelPair := Label × Label
abbrev LabelTriple := Label × Label × Label

def pairKeys : List Label → List LabelPair
  | [] => []
  | x::xs => (xs.map (fun y => (x,y))) ++ pairKeys xs

def triangleKeys : List Label → List LabelTriple
  | [] => []
  | x::xs => ((pairKeys xs).map (fun q => (x,q.1,q.2))) ++ triangleKeys xs

def choose2rec : Nat → Nat
  | 0 => 0
  | n+1 => n + choose2rec n

def choose3rec : Nat → Nat
  | 0 => 0
  | n+1 => choose2rec n + choose3rec n

theorem pairKeys_length (L : List Label) : (pairKeys L).length = choose2rec L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [pairKeys,choose2rec,ih]

theorem triangleKeys_length (L : List Label) : (triangleKeys L).length = choose3rec L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [triangleKeys,choose3rec,ih,pairKeys_length]

theorem mem_pairKeys_sorted {L : List Label}
    (hL : L.Pairwise (fun x y => x.val < y.val)) {a b : Label} :
    (a,b) ∈ pairKeys L ↔ a ∈ L ∧ b ∈ L ∧ a.val < b.val := by
  induction L with
  | nil => simp [pairKeys]
  | cons x xs ih =>
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hL
      rw [pairKeys,List.mem_append,ih hxs]
      constructor
      · intro h
        rcases h with h | h
        · obtain ⟨y,hy,he⟩ := List.mem_map.mp h
          obtain ⟨hxa,hyb⟩ := Prod.mk.inj he
          subst a
          subst b
          exact ⟨by simp,by simp [hy],hx y hy⟩
        · exact ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2.1,h.2.2⟩
      · rintro ⟨ha,hb,hab⟩
        rcases List.mem_cons.mp ha with h | h
        · subst a
          rcases List.mem_cons.mp hb with h | h
          · subst b
            exact False.elim (Nat.lt_irrefl _ hab)
          · exact .inl (List.mem_map.mpr ⟨b,h,rfl⟩)
        · rcases List.mem_cons.mp hb with h' | h'
          · subst b
            exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt (hx a h))) hab)
          · exact .inr ⟨h,h',hab⟩

theorem mem_triangleKeys_sorted {L : List Label}
    (hL : L.Pairwise (fun x y => x.val < y.val)) {a b c : Label} :
    (a,b,c) ∈ triangleKeys L ↔
      a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ a.val < b.val ∧ b.val < c.val := by
  induction L with
  | nil => simp [triangleKeys]
  | cons x xs ih =>
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hL
      rw [triangleKeys,List.mem_append,ih hxs]
      constructor
      · intro h
        rcases h with h | h
        · obtain ⟨⟨y,z⟩,hyz,he⟩ := List.mem_map.mp h
          obtain ⟨hxa,hyz'⟩ := Prod.mk.inj he
          obtain ⟨hyb,hzc⟩ := Prod.mk.inj hyz'
          subst a
          subst b
          subst c
          obtain ⟨hy,hz,hlt⟩ := (mem_pairKeys_sorted hxs).mp hyz
          exact ⟨by simp,by simp [hy],by simp [hz],hx y hy,hlt⟩
        · obtain ⟨ha,hb,hc,hlt,hlt'⟩ := h
          exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,
            List.mem_cons_of_mem _ hc,hlt,hlt'⟩
      · rintro ⟨ha,hb,hc,hlt,hlt'⟩
        have hx_le_a : x.val ≤ a.val := by
          rcases List.mem_cons.mp ha with h | h
          · subst a; exact Nat.le_refl _
          · exact Nat.le_of_lt (hx a h)
        have hxb : x.val < b.val := Nat.lt_of_le_of_lt hx_le_a hlt
        have hxc : x.val < c.val := Nat.lt_trans hxb hlt'
        have hb' : b ∈ xs := by
          rcases List.mem_cons.mp hb with h | h
          · subst b; exact False.elim (Nat.lt_irrefl _ hxb)
          · exact h
        have hc' : c ∈ xs := by
          rcases List.mem_cons.mp hc with h | h
          · subst c; exact False.elim (Nat.lt_irrefl _ hxc)
          · exact h
        rcases List.mem_cons.mp ha with h | h
        · subst a
          exact .inl (List.mem_map.mpr ⟨(b,c),(mem_pairKeys_sorted hxs).mpr ⟨hb',hc',hlt'⟩,rfl⟩)
        · exact .inr ⟨h,hb',hc',hlt,hlt'⟩

theorem map_nodup_of_injective {α β : Type} {L : List α} (hL : L.Nodup)
    {f : α → β} (hf : Function.Injective f) : (L.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp hL).imp (fun hne he => hne (hf he))

theorem pairKeys_nodup {L : List Label} (hL : L.Pairwise (fun x y => x.val < y.val)) :
    (pairKeys L).Nodup := by
  induction L with
  | nil => simp [pairKeys]
  | cons x xs ih =>
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hL
      have hxn : xs.Nodup := List.nodup_iff_pairwise_ne.mpr (hxs.imp (fun {x y} h he => by subst y; exact Nat.lt_irrefl _ h))
      apply no_dup_append_of_neq (map_nodup_of_injective hxn (fun a b he => (Prod.mk.inj he).2)) (ih hxs)
      intro p hp q hq he
      subst q
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      have hxx := (mem_pairKeys_sorted hxs).mp hq
      exact Nat.lt_irrefl _ (hx x hxx.1)

theorem triangleKeys_nodup {L : List Label} (hL : L.Pairwise (fun x y => x.val < y.val)) :
    (triangleKeys L).Nodup := by
  induction L with
  | nil => simp [triangleKeys]
  | cons x xs ih =>
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hL
      apply no_dup_append_of_neq (map_nodup_of_injective (pairKeys_nodup hxs)
        (fun a b he => Prod.ext (Prod.mk.inj (Prod.mk.inj he).2).1 (Prod.mk.inj (Prod.mk.inj he).2).2)) (ih hxs)
      intro p hp q hq he
      subst q
      obtain ⟨⟨y,z⟩,hyz,rfl⟩ := List.mem_map.mp hp
      have hxx := (mem_triangleKeys_sorted hxs).mp hq
      exact Nat.lt_irrefl _ (hx x hxx.1)

#print axioms mem_triangleKeys_sorted
#print axioms triangleKeys_nodup
end ShanDenseSemantics


namespace ShanDenseSemantics

def goodTriangleB (H : List Mask) (v : LabelTriple) : Bool :=
  !pairUsedB H v.1 v.2.1 && !pairUsedB H v.1 v.2.2 && !pairUsedB H v.2.1 v.2.2

def ambientGoodTriangleList (H : List Mask) : List LabelTriple :=
  (List.finRange 14).flatMap (fun i =>
    (List.finRange 14).flatMap (fun j =>
      ((List.finRange 14).filter (fun k =>
        decide (i.val < j.val ∧ j.val < k.val) &&
        (!pairUsedB H i j && !pairUsedB H i k && !pairUsedB H j k))).map
        (fun k => (i,j,k))))

theorem ambientGoodTriangleList_length (H : List Mask) :
    (ambientGoodTriangleList H).length = leaveTriangles H := by
  simp only [ambientGoodTriangleList,leaveTriangles,List.length_flatMap,List.length_map]

def insertTriangle (q : LabelPair) (r : Label) : LabelTriple :=
  if r.val < q.1.val then (r,q.1,q.2)
  else if r.val < q.2.val then (q.1,r,q.2)
  else (q.1,q.2,r)

def badPairExtensions (L : List Label) (q : LabelPair) : List LabelTriple :=
  ((L.erase q.1).erase q.2).map (insertTriangle q)

def usedInside (H : List Mask) (L : List Label) : List LabelPair :=
  (pairKeys L).filter (fun q => pairUsedB H q.1 q.2)

private theorem strict_nodup {L : List Label}
    (hL : L.Pairwise (fun x y => x.val < y.val)) : L.Nodup :=
  List.nodup_iff_pairwise_ne.mpr (hL.imp (fun {x y} h e => by subst y; exact Nat.lt_irrefl _ h))

theorem badPairExtensions_length {L : List Label}
    (hL : L.Pairwise (fun x y => x.val < y.val)) {q : LabelPair} (hq : q ∈ pairKeys L) :
    (badPairExtensions L q).length = L.length-2 := by
  rcases q with ⟨a,b⟩
  obtain ⟨ha,hb,hlt⟩ := (mem_pairKeys_sorted hL).mp hq
  have hne : b ≠ a := by intro h; subst b; exact Nat.lt_irrefl _ hlt
  have hb' := (strict_nodup hL).mem_erase_iff.mpr ⟨hne,hb⟩
  rw [badPairExtensions,List.length_map,List.length_erase_of_mem hb',List.length_erase_of_mem ha]
  omega

private theorem in_double_erase {L : List Label} (hn : L.Nodup)
    {a b c : Label} (hc : c ∈ L) (hca : c ≠ a) (hcb : c ≠ b) :
    c ∈ (L.erase a).erase b := ((hn.erase a).mem_erase_iff).mpr ⟨hcb,hn.mem_erase_iff.mpr ⟨hca,hc⟩⟩

theorem triple_defect_cover {H : List Mask} {L : List Label}
    (hL : L.Pairwise (fun x y => x.val < y.val)) :
    ((triangleKeys L).filter (fun v => !goodTriangleB H v)) ⊆
      (usedInside H L).flatMap (badPairExtensions L) := by
  intro v hv
  rcases v with ⟨a,b,c⟩
  obtain ⟨he,hnb⟩ := List.mem_filter.mp hv
  obtain ⟨ha,hb,hc,hab,hbc⟩ := (mem_triangleKeys_sorted hL).mp he
  have hac := Nat.lt_trans hab hbc
  have neab : a ≠ b := fun he => (Nat.ne_of_lt hab) (congrArg Fin.val he)
  have neac : a ≠ c := fun he => (Nat.ne_of_lt hac) (congrArg Fin.val he)
  have nebc : b ≠ c := fun he => (Nat.ne_of_lt hbc) (congrArg Fin.val he)
  have hn := strict_nodup hL
  by_cases h1 : pairUsedB H a b = true
  · have hPair : (a,b) ∈ usedInside H L := List.mem_filter.mpr
      ⟨(mem_pairKeys_sorted hL).mpr ⟨ha,hb,hab⟩,h1⟩
    refine List.mem_flatMap.mpr ⟨(a,b),hPair,List.mem_map.mpr ⟨c,
      in_double_erase hn hc neac.symm nebc.symm,?_⟩⟩
    simp [insertTriangle,Nat.not_lt_of_ge (Nat.le_of_lt hac),Nat.not_lt_of_ge (Nat.le_of_lt hbc)]
  by_cases h2 : pairUsedB H a c = true
  · have hPair : (a,c) ∈ usedInside H L := List.mem_filter.mpr
      ⟨(mem_pairKeys_sorted hL).mpr ⟨ha,hc,hac⟩,h2⟩
    refine List.mem_flatMap.mpr ⟨(a,c),hPair,List.mem_map.mpr ⟨b,
      in_double_erase hn hb neab.symm nebc,?_⟩⟩
    simp [insertTriangle,Nat.not_lt_of_ge (Nat.le_of_lt hab),hbc]
  have h3 : pairUsedB H b c = true := by
    cases h : pairUsedB H b c
    · have h1' : pairUsedB H a b = false := Bool.eq_false_iff.mpr h1
      have h2' : pairUsedB H a c = false := Bool.eq_false_iff.mpr h2
      simp [goodTriangleB,h1',h2',h] at hnb
    · rfl
  have hPair : (b,c) ∈ usedInside H L := List.mem_filter.mpr
    ⟨(mem_pairKeys_sorted hL).mpr ⟨hb,hc,hbc⟩,h3⟩
  refine List.mem_flatMap.mpr ⟨(b,c),hPair,List.mem_map.mpr ⟨a,
    in_double_erase hn ha neab neac,?_⟩⟩
  simp [insertTriangle,hab]

theorem triangle_loss_bound {H : List Mask} {L : List Label}
    (hL : L.Pairwise (fun x y => x.val < y.val)) :
    choose3rec L.length ≤ leaveTriangles H + (L.length-2)*(usedInside H L).length := by
  let allT := triangleKeys L
  let goodT := allT.filter (goodTriangleB H)
  let badT := allT.filter (fun t => !goodTriangleB H t)
  have hN := triangleKeys_nodup hL
  have hBadN : badT.Nodup := hN.filter _
  have hGoodN : goodT.Nodup := hN.filter _
  have hSum : goodT.length + badT.length = allT.length := by
    have h := List.length_eq_countP_add_countP (goodTriangleB H) (l := allT)
    simpa [goodT,badT,List.countP_eq_length_filter] using h.symm
  have hBad := hBadN.length_le_of_subset (triple_defect_cover (H:=H) hL)
  have hBound : ((usedInside H L).flatMap (badPairExtensions L)).length ≤
      (L.length-2)*(usedInside H L).length := by
    apply flatMap_length_le_uniform
    intro t ht
    exact Nat.le_of_eq (badPairExtensions_length hL (List.mem_filter.mp ht).1)
  have hGoodSub : goodT ⊆ ambientGoodTriangleList H := by
    intro t ht
    rcases t with ⟨a,b,c⟩
    obtain ⟨htK,htGood⟩ := List.mem_filter.mp ht
    obtain ⟨_,_,_,hab,hbc⟩ := (mem_triangleKeys_sorted hL).mp htK
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_finRange a,List.mem_flatMap.mpr ⟨b,List.mem_finRange b,?_⟩⟩
    apply List.mem_map.mpr
    refine ⟨c,List.mem_filter.mpr ⟨List.mem_finRange c,?_⟩,rfl⟩
    have hc : (!pairUsedB H a b && !pairUsedB H a c && !pairUsedB H b c) = true := htGood
    simp [hab,hbc,Bool.and_assoc] at hc ⊢
    exact hc
  have hg := hGoodN.length_le_of_subset hGoodSub
  rw [ambientGoodTriangleList_length] at hg
  change goodT.length + badT.length = (triangleKeys L).length at hSum
  rw [triangleKeys_length] at hSum
  change badT.length ≤ ((usedInside H L).flatMap (badPairExtensions L)).length at hBad
  omega

#print axioms triangle_loss_bound
end ShanDenseSemantics


namespace ShanDenseSemantics

private theorem count_increment_column (f : Label → Label → Bool) (a : Label)
    (L Q : List Label) :
    (Q.map (fun p => (a::L).countP (f p))).sum =
      (Q.map (fun p => L.countP (f p))).sum + Q.countP (fun p => f p a) := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
      cases h : f q a <;> simp [ih,h] <;> omega

theorem symmetric_pair_sum (f : Label → Label → Bool)
    (hsym : ∀ p q, f p q = f q p) (hself : ∀ p, f p p = false) (L : List Label) :
    (L.map (fun p => L.countP (f p))).sum = 2*(pairKeys L).countP (fun q => f q.1 q.2) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.map_cons,List.sum_cons,pairKeys,List.countP_append,List.countP_map,Function.comp_def]
      have hHead : (a::L).countP (f a) = L.countP (f a) := by
        rw [List.countP_cons,hself]
        rfl
      rw [hHead,count_increment_column,ih]
      have hRev : (fun p => f p a) = f a := funext (fun p => hsym p a)
      rw [hRev]
      have hEta : L.countP (fun x => f a x) = L.countP (f a) := rfl
      rw [hEta]
      omega

theorem degreeLabels_sorted (H : List Mask) (n : Nat) :
    (degreeLabels H n).Pairwise (fun x y => x.val < y.val) := by
  have h : (List.finRange 14).Pairwise (fun (x y : Label) => x.val < y.val) := by
    decide +kernel
  exact h.filter _

theorem leave_used_pair_partition {H : List Mask} {L : List Label}
    (hL : L.Pairwise (fun x y => x.val < y.val)) :
    (pairKeys L).countP (fun q => leaveAdjB H q.1 q.2) +
      (usedInside H L).length = choose2rec L.length := by
  have h := List.length_eq_countP_add_countP (fun q : LabelPair => pairUsedB H q.1 q.2)
    (l := pairKeys L)
  have he : (pairKeys L).countP (fun q => decide ¬pairUsedB H q.1 q.2 = true) =
      (pairKeys L).countP (fun q => leaveAdjB H q.1 q.2) := by
    apply List.countP_congr
    intro ⟨p,q⟩ hpq
    have hp' := ((mem_pairKeys_sorted hL).mp hpq).2.2
    have hne : q ≠ p := by intro h; subst q; exact Nat.lt_irrefl _ hp'
    simp [leaveAdjB,hne]
  rw [he,pairKeys_length] at h
  change _ + ((pairKeys L).filter (fun q => pairUsedB H q.1 q.2)).length = _
  rw [← List.countP_eq_length_filter]
  omega

theorem low_neighbor_split {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H)
    {p : Label} (hp : p ∈ degreeLabels H 4) :
    (higherLeave H p).length + (degreeLabels H 4).countP (leaveAdjB H p) = 5 := by
  have h4 := mem_degreeLabels.mp hp
  let L := leaveNeighbors H p
  let same := L.filter (fun q => decide (labelDegree H q ≤ labelDegree H p))
  have hSum := List.length_eq_countP_add_countP (fun q => decide (labelDegree H p < labelDegree H q)) (l := L)
  have hParts : L.length = (higherLeave H p).length + same.length := by
    simpa [List.countP_eq_length_filter,higherLeave,same,L] using hSum
  have hP : same.Perm ((degreeLabels H 4).filter (leaveAdjB H p)) := by
    have hN1 : same.Nodup := (((List.nodup_finRange 14).erase p).filter _).filter _
    have hN2 : ((degreeLabels H 4).filter (leaveAdjB H p)).Nodup :=
      ((List.nodup_finRange 14).filter _).filter _
    apply (List.perm_ext_iff_of_nodup hN1 hN2).mpr
    intro q
    change q ∈ (L.filter (fun q => decide (labelDegree H q ≤ labelDegree H p))) ↔ _
    simp only [List.mem_filter,decide_eq_true_eq,mem_degreeLabels,leaveAdjB_true]
    constructor
    · rintro ⟨hq,hLe⟩
      have hq4 := hMin q
      change 4 ≤ labelDegree H q at hq4
      exact ⟨by omega,hq⟩
    · rintro ⟨hq,hh⟩
      exact ⟨hh,by omega⟩
  have hh : same.length = (degreeLabels H 4).countP (leaveAdjB H p) := by
    calc
      same.length = ((degreeLabels H 4).filter (leaveAdjB H p)).length := hP.length_eq
      _ = _ := List.countP_eq_length_filter.symm
  rw [hh] at hParts
  change leaveDegree H p = _ at hParts
  rw [leaveDegree_eq htr hl hN,h4] at hParts
  omega

theorem actual_low_cross_formula {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H) :
    lowCrossCount H +
      2*(pairKeys (degreeLabels H 4)).countP (fun q => leaveAdjB H q.1 q.2) =
      5*(degreeLabels H 4).length := by
  let low := degreeLabels H 4
  let hi (p : Label) := (higherLeave H p).length
  let lo (p : Label) := low.countP (leaveAdjB H p)
  have hSum (L : List Label) (h : L ⊆ low) :
      (L.map hi).sum + (L.map lo).sum = 5*L.length := by
    induction L with
    | nil => rfl
    | cons x xs ih =>
        have hx : x ∈ low := h (List.mem_cons_self ..)
        have h1 := low_neighbor_split htr hl hN hMin hx
        change hi x+lo x=5 at h1
        have h2 := ih (fun y hy => h (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
        omega
  have hh := hSum low (by intro t ht; exact ht)
  have hh' : (low.map lo).sum = 2*(pairKeys low).countP (fun q => leaveAdjB H q.1 q.2) :=
    symmetric_pair_sum (leaveAdjB H) (leaveAdjB_comm H) (fun p => by simp [leaveAdjB]) low
  rw [hh'] at hh
  exact hh

theorem actual_a5_triangle_loss {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H) (h5 : degreeProfileCount H 4 = 5) :
    35 ≤ 2*leaveTriangles H+3*lowCrossCount H := by
  let L := degreeLabels H 4
  let e := (pairKeys L).countP (fun q => leaveAdjB H q.1 q.2)
  let p := (usedInside H L).length
  have hLen : L.length = 5 := (degreeLabels_len H 4).trans h5
  have h1 := leave_used_pair_partition (H := H) (degreeLabels_sorted H 4)
  change e+p = choose2rec L.length at h1
  rw [hLen] at h1
  change e+p=10 at h1
  have h2 := actual_low_cross_formula htr hl hN hMin
  change lowCrossCount H+2*e=5*L.length at h2
  rw [hLen] at h2
  have h3 := triangle_loss_bound (H:=H) (degreeLabels_sorted H 4)
  change choose3rec L.length ≤ leaveTriangles H+(L.length-2)*p at h3
  rw [hLen] at h3
  change 10 ≤ leaveTriangles H+3*p at h3
  omega

theorem actual_a6_triangle_loss {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H) (h6 : degreeProfileCount H 4 = 6) :
    20 ≤ leaveTriangles H+2*lowCrossCount H := by
  let L := degreeLabels H 4
  let e := (pairKeys L).countP (fun q => leaveAdjB H q.1 q.2)
  let p := (usedInside H L).length
  have hLen : L.length = 6 := (degreeLabels_len H 4).trans h6
  have h1 := leave_used_pair_partition (H := H) (degreeLabels_sorted H 4)
  change e+p = choose2rec L.length at h1
  rw [hLen] at h1
  change e+p=15 at h1
  have h2 := actual_low_cross_formula htr hl hN hMin
  change lowCrossCount H+2*e=5*L.length at h2
  rw [hLen] at h2
  have h3 := triangle_loss_bound (H:=H) (degreeLabels_sorted H 4)
  change choose3rec L.length ≤ leaveTriangles H+(L.length-2)*p at h3
  rw [hLen] at h3
  change 20 ≤ leaveTriangles H+4*p at h3
  omega

theorem force_four_if_exact_moment {H : List Mask} (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H)
    (hMoment : 2*remainderScore H =
      scaledMomentBase H.length (degreeProfileCount H 4) (degreeProfileCount H 5)
        (degreeProfileCount H 6) + 3*(leaveEnergy H : Int)+6*(leaveTriangles H : Int)) :
    ∃ a ∈ H, ∃ b ∈ H, disjoint a b ∧ 4 ≤ (residue H a b).length := by
  have degreeProfile := ambient_degree_profile htr hl hN hMin
  have h5 (h : degreeProfileCount H 4 = 5) : H.length = 24 := by
    rcases hm with hc | hc
    · exact hc
    · omega
  have h6 (h : degreeProfileCount H 4 = 6) : H.length = 24 := by
    rcases hm with hc | hc
    · exact hc
    · omega
  exact force_four_of_verified_moment_and_corrections hm htr hl hN hMin hMoment
    (fun h => a5_of_triangle_loss (h5 h) h htr hl hN hMin (actual_a5_triangle_loss htr hl hN hMin h))
    (fun h => a6_of_triangle_loss (h6 h) h htr hl hN hMin (actual_a6_triangle_loss htr hl hN hMin h))

#print axioms actual_a5_triangle_loss
#print axioms actual_a6_triangle_loss
#print axioms force_four_if_exact_moment
end ShanDenseSemantics
