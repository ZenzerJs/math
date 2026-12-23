import ShanRankNineB50Core

namespace OML.ShanR9A0
open List
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

private theorem subset_length {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := sub (List.mem_cons_self)
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp nd
    have hsub : xs ⊆ ys.erase a := by
      intro x hx
      have hn : x ≠ a := fun e => hnot (e ▸ hx)
      exact (List.mem_erase_of_ne hn).mpr (sub (List.mem_cons.mpr (.inr hx)))
    have ht := ih hnd hsub
    rw [List.length_erase_of_mem ha] at ht
    have p := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem nodup_map_of_injOn {α β : Type} (L : List α) (f : α → β) (nd : L.Nodup)
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a=b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih hn (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro hb
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hb
    exact ha ((inj b (by simp [hb]) a (by simp) eq) ▸ hb)


def localDegree (F : List (List (Fin 13))) (x : Fin 13) : Nat :=
  F.countP (fun e=>e.contains x)

theorem localDegree_filter (F : List (List (Fin 13))) (x : Fin 13) :
    localDegree F x = (F.filter (fun e=>e.contains x)).length :=
  List.countP_eq_length_filter

private theorem degree_sum_cons (U : List (Fin 13)) (e : List (Fin 13))
    (F : List (List (Fin 13))) :
    (U.map (localDegree (e::F))).sum =
      (U.filter (fun x=>e.contains x)).length+(U.map (localDegree F)).sum := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    by_cases h : a∈e <;>
      simp [localDegree,h] at ih ⊢ <;> omega

private theorem degree_sum_exact (F : List (List (Fin 13))) (h3 : ∀ e∈F,NTriple e) :
    ((List.finRange 13).map (localDegree F)).sum = 3*F.length := by
  induction F with
  | nil => decide
  | cons a F ih =>
    rw [degree_sum_cons,ih (fun e he=>h3 e (by simp [he]))]
    have eq : List.Perm ((List.finRange 13).filter (fun x=>a.contains x)) a := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (h3 a (by simp)).2).mpr
      intro x
      simp
    rw [eq.length_eq,(h3 a (by simp)).1,List.length_cons]
    omega

private theorem list_sum_lower_of_each {α : Type} (U : List α)
    (f : α→Nat) (b : Nat) (h : ∀ x∈U,b≤f x) :
    b*U.length ≤ (U.map f).sum := by
  induction U with
  | nil => simp
  | cons a U ih =>
    have ha := h a (by simp)
    have rest := ih (fun e he=>h e (by simp [he]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem min_degree_three_at_least_thirteen (F : List (List (Fin 13)))
    (h3 : ∀ e∈F,NTriple e) (mnd : ∀ x : Fin 13, 3≤localDegree F x) :
    13≤F.length := by
  have n := list_sum_lower_of_each (List.finRange 13) (localDegree F) 3 (fun x _=>mnd x)
  rw [degree_sum_exact F h3,List.length_finRange] at n
  omega

private theorem list_flatMap_bound {α β : Type} (U : List α) (f : α→List β)
    (b : Nat) (h : ∀ x∈U,(f x).length≤b) :
    (U.flatMap f).length≤b*U.length := by
  induction U with
  | nil => simp
  | cons a U ih =>
    have ha := h a (by simp)
    have rest := ih (fun e he=>h e (by simp [he]))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

private theorem avoid_or_overlap (A B : List (Fin 13)) (h : ¬Disjoint A B) :
    ∃ x∈A,x∈B := by
  apply Classical.byContradiction
  intro hh
  exact h (fun x hx hy=>hh ⟨x,hx,hy⟩)

theorem at_least_eight_has_disjoint_pair (F : List (List (Fin 13))) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (many : 8≤F.length) :
    ∃ A∈F,∃ B∈F,Disjoint A B := by
  classical
  apply Classical.byContradiction
  intro bad
  have overlap (e f : List (Fin 13)) (he : e∈F) (hf : f∈F) : ∃ y∈e,y∈f :=
    avoid_or_overlap e f (fun h => bad ⟨e,he,f,hf,h⟩)
  by_cases haveBig : ∃ x : Fin 13, 4≤localDegree F x
  · obtain ⟨x,hx⟩ := haveBig
    let S := F.filter (fun e=>e.contains x)
    have sf {e : List (Fin 13)} (he : e∈S) : e∈F ∧ x∈e :=
      ⟨(List.mem_filter.mp he).1,List.contains_iff_mem.mp (List.mem_filter.mp he).2⟩
    have all (e : List (Fin 13)) (he : e∈F) : x∈e := by
      apply Classical.byContradiction
      intro notX
      let witness (f : {f : List (Fin 13) // f∈S}) := overlap e f.val he (sf f.property).1
      let p (f : {f : List (Fin 13) // f∈S}) := Classical.choose (witness f)
      have pM (f : {f : List (Fin 13) // f∈S}) : p f∈e ∧ p f∈f.val := Classical.choose_spec (witness f)
      have pf (f g : {f : List (Fin 13) // f∈S}) (eq : p f=p g) : f=g := by
        apply Subtype.ext
        apply Classical.byContradiction
        intro hne
        have rg := (eq.symm ▸ (pM g).2 : p f∈g.val)
        have eq2 := lin f.val (sf f.property).1 g.val (sf g.property).1 hne
          (p f) x (pM f).2 rg (sf f.property).2 (sf g.property).2
        exact notX (eq2 ▸ (pM f).1)
      have attachNd : S.attach.Nodup := by
        have V : (S.attach.map Subtype.val).Nodup := by
          rw [List.attach_map_subtype_val]
          exact nd.filter _
        exact (List.pairwise_map.mp V).imp (fun h e=>h (congrArg Subtype.val e))
      have allN := nodup_map_of_injOn S.attach p attachNd (fun f _ g _ eq=>pf f g eq)
      have sub : S.attach.map p ⊆ e := fun {_} hk => by
        obtain ⟨f,_,rfl⟩ := List.mem_map.mp hk
        exact (pM f).1
      have ub := subset_length allN sub
      rw [List.length_map,List.length_attach,(h3 e he).1] at ub
      rw [localDegree_filter] at hx
      change 4≤S.length at hx
      omega
    let U := (List.finRange 13).erase x
    have uLen : U.length=12 := by
      unfold U
      rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
    have cap := star_degree_bound F x U nd (fun e he=>⟨h3 e he,all e he⟩) lin (by
      intro e he y hy
      have ne := ((h3 e he).2.mem_erase_iff.mp hy).1
      exact (List.mem_erase_of_ne ne).mpr (List.mem_finRange _))
    omega
  · have small (x : Fin 13) : localDegree F x≤3 := by
      have nq : ¬4≤localDegree F x := fun h=>haveBig ⟨x,h⟩
      omega
    have hne : F≠[] := by
      intro e
      simp [e] at many
    obtain ⟨A,hA⟩ := List.exists_mem_of_ne_nil F hne
    let G := F.erase A
    let s := fun x => G.filter (fun e=>e.contains x)
    have sLen (x : Fin 13) (hx : x∈A) : (s x).length ≤ 2 := by
      have t := small x
      rw [localDegree_filter] at t
      have fEq : List.Perm ((F.filter (fun e=>e.contains x)).erase A) (s x) := by
        apply (List.perm_ext_iff_of_nodup ((nd.filter _).erase A) ((nd.erase A).filter _)).mpr
        intro e
        have fnd : (F.filter (fun e=>e.contains x)).Nodup := nd.filter _
        rw [fnd.mem_erase_iff,List.mem_filter]
        rw [List.mem_filter,nd.mem_erase_iff]
        exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h=>⟨h.1.1,h.1.2,h.2⟩⟩
      have aIn : A∈F.filter (fun e=>e.contains x) := List.mem_filter.mpr ⟨hA,List.contains_iff_mem.mpr hx⟩
      have l := List.length_erase_of_mem aIn
      rw [fEq.length_eq] at l
      omega
    have gc : G ⊆ A.flatMap s := by
      intro e he
      obtain ⟨x,ha,hx⟩ := overlap A e hA (List.mem_of_mem_erase he)
      exact List.mem_flatMap.mpr ⟨x,ha,List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr hx⟩⟩
    have cap := subset_length (nd.erase A) gc
    have all := list_flatMap_bound A s 2 sLen
    rw [(h3 A hA).1] at all
    change (F.erase A).length≤_ at cap
    rw [List.length_erase_of_mem hA] at cap
    omega

#print axioms min_degree_three_at_least_thirteen
#print axioms at_least_eight_has_disjoint_pair
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 7000000
set_option maxRecDepth 28000

def disjointDegree (F : List (List (Fin 13))) (e : List (Fin 13)) : Nat :=
  F.countP (fun f=> !(hit e f))

private theorem overlap_hit (e f : List (Fin 13)) :
    hit e f=true ↔ ∃ x∈e,x∈f := by
  unfold hit
  simp only [List.any_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨x,hx,hy⟩=>⟨x,hy,hx⟩,fun ⟨x,hy,hx⟩=>⟨x,hx,hy⟩⟩

private theorem count_complement {α : Type} (s : List α) (p : α→Bool) :
    s.countP p + s.countP (fun x=> !(p x)) = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases e:p a <;> simp [e] <;> omega

theorem degree_at_most_six (F : List (List (Fin 13))) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (x : Fin 13) : localDegree F x≤6 := by
  let S := F.filter (fun e=>e.contains x)
  let U := (List.finRange 13).erase x
  have a (e : List (Fin 13)) (he : e∈S) : e∈F ∧ x∈e :=
    ⟨(List.mem_filter.mp he).1,List.contains_iff_mem.mp (List.mem_filter.mp he).2⟩
  have cap := star_degree_bound S x U (nd.filter _) (fun e he=>⟨h3 e (a e he).1,(a e he).2⟩)
    (fun e he f hf => lin e (a e he).1 f (a f hf).1) (by
      intro e he y hy
      exact (List.mem_erase_of_ne ((h3 e (a e he).1).2.mem_erase_iff.mp hy).1).mpr (List.mem_finRange _))
  have lU : U.length=12 := by
    unfold U
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
  change 2*S.length≤U.length at cap
  rw [lU] at cap
  rw [localDegree_filter]
  exact Nat.le_of_mul_le_mul_left cap (by decide : 0<2)

private theorem sum_degree_restrict (U : List (Fin 13)) (G : List (List (Fin 13))) :
    (U.map (localDegree G)).sum = (G.map (fun e=>(U.filter (fun i=>e.contains i)).length)).sum := by
  induction G with
  | nil =>
    induction U with
    | nil => rfl
    | cons a as ih => simp [localDegree] at ih ⊢; exact ih
  | cons a as ih =>
    rw [degree_sum_cons,ih,List.map_cons,List.sum_cons]

private theorem filter_unique_of_linear
    {F : List (List (Fin 13))} (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    {A B : List (Fin 13)} (ha : A∈F) (hb : B∈F) (dif : A≠B) :
    (A.filter (fun x=>B.contains x)).length = if hit A B then 1 else 0 := by
  by_cases h : hit A B=true
  · obtain ⟨i,hi,hb⟩ := (overlap_hit A B).mp h
    let S := A.filter (fun x=>B.contains x)
    have in' : i∈S := List.mem_filter.mpr ⟨hi,List.contains_iff_mem.mpr hb⟩
    have sub : S⊆[i] := fun {j} hj=>by
      obtain ⟨ha',hb'⟩ := List.mem_filter.mp hj
      exact List.mem_singleton.mpr (lin A ha B ‹B∈F› dif j i ha'
        (List.contains_iff_mem.mp hb') hi hb)
    have le := subset_length ((h3 A ha).2.filter _) sub
    have pl := List.length_pos_of_mem in'
    change S.length≤1 at le
    simp [h]
    exact Nat.le_antisymm le pl
  · rw [show hit A B=false from by cases H:hit A B <;> simp_all]
    have eq : A.filter (fun x=>B.contains x) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨ha',hb'⟩ := List.mem_filter.mp hi
      exact h ((overlap_hit A B).mpr ⟨i,ha',List.contains_iff_mem.mp hb'⟩)
    rw [eq]
    rfl

private theorem count_as_sum {α : Type} (L : List α) (p : α→Bool) :
    (L.map (fun e => if p e then 1 else 0)).sum = L.countP p := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,List.countP_cons,ih,Nat.add_comm]

private theorem sum_map_plus {α : Type} (L : List α) (f g : α→Nat) :
    (L.map fun x=>f x+g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem map_const_mult {α : Type} (L : List α) (b : Nat) :
    (L.map (fun _ => b)).sum = L.length*b := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]; omega

theorem edge_degree_plus_disjoint {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) {A : List (Fin 13)} (ha : A∈F) :
    (A.map (localDegree F)).sum + disjointDegree F A = F.length+2 := by
  let G := F.erase A
  have p : List.Perm F (A::G) := List.perm_cons_erase ha
  have fs : ∀ e∈G,e∈F := fun _ he=>List.mem_of_mem_erase he
  have ndA := h3 A ha
  have me : hit A A=true := by
    have hne : A≠[] := fun h=>by have q:=ndA.1; simp [h] at q
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil A hne
    exact (overlap_hit A A).mpr ⟨i,hi,hi⟩
  have dg : disjointDegree F A=G.countP (fun e=> !(hit A e)) := by
    unfold disjointDegree
    rw [p.countP_eq,List.countP_cons]
    simp [me]
  have hloc : A.map (localDegree F) = A.map (fun i=>localDegree G i + 1) := by
    apply List.map_congr_left
    intro i hi
    unfold localDegree
    rw [p.countP_eq,List.countP_cons]
    simp [hi]
  have gm : (A.map (localDegree G)).sum = G.countP (hit A) := by
    rw [sum_degree_restrict,←count_as_sum]
    congr 1
    apply List.map_congr_left
    intro e he
    exact filter_unique_of_linear h3 lin ha (fs e he) (nd.mem_erase_iff.mp he).1.symm
  rw [dg,hloc,sum_map_plus,gm,map_const_mult,ndA.1]
  have sum := count_complement G (hit A)
  have len : G.length+1=F.length := by
    have q := p.length_eq
    simpa [Nat.add_comm] using q.symm
  omega

private theorem weighted_sum_switch {α β : Type} (A : List α) (B : List β) (w : α→β→Nat) :
    (A.map (fun a=>(B.map (w a)).sum)).sum =
    (B.map (fun b=>(A.map (fun a=>w a b)).sum)).sum := by
  induction A with
  | nil => simp [map_const_mult]
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [sum_map_plus,ih]

private theorem bool_weight_count {α : Type} (U : List α) (p : α→Bool) (d : Nat) :
    (U.map (fun e => if p e then d else 0)).sum = U.countP p * d := by
  induction U with
  | nil => simp
  | cons a as ih =>
    cases e:p a <;> simp [e,ih,Nat.add_mul,Nat.add_comm]

private theorem perm_nat_sum {L R : List Nat} (p : List.Perm L R) : L.sum=R.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem local_degree_square_count (F : List (List (Fin 13)))
    (h3 : ∀ e∈F,NTriple e) :
    (F.map (fun e=>(e.map (localDegree F)).sum)).sum =
    ((List.finRange 13).map (fun x=>localDegree F x * localDegree F x)).sum := by
  let U := List.finRange 13
  have mv : (F.map (fun e=>(e.map (localDegree F)).sum)).sum =
      (F.map (fun e=>(U.map (fun i=>if i∈e then localDegree F i else 0)).sum)).sum := by
    congr 1
    apply List.map_congr_left
    intro e he
    have p : List.Perm (U.filter (fun x=>e.contains x)) e := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (h3 e he).2).mpr
      simp
    have ind (V : List (Fin 13)) :
        ((V.filter (fun x=>e.contains x)).map (localDegree F)).sum =
        (V.map (fun i=>if i∈e then localDegree F i else 0)).sum := by
      induction V with
      | nil => rfl
      | cons a as ih =>
        simp only [List.contains_eq_mem] at ih
        by_cases h:a∈e <;> simp [h,ih]
    apply Eq.trans _ (ind U)
    exact perm_nat_sum (p.symm.map (localDegree F))
  rw [mv,weighted_sum_switch]
  congr 1
  apply List.map_congr_left
  intro x _
  simpa [localDegree] using bool_weight_count F (fun e=>e.contains x) (localDegree F x)

private theorem sum_edge_lower {α : Type} (F : List α) (w : α→Nat) (b : Nat)
    (h : ∀ a∈F,b≤w a) : F.length*b ≤ (F.map w).sum := by
  simpa [Nat.mul_comm] using list_sum_lower_of_each F w b h

private theorem sum_le_shift {α : Type} (L : List α) (f g : α→Nat) (b : Nat)
    (h : ∀ x∈L,f x+b≤g x) : (L.map f).sum+L.length*b≤(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hx := h a (by simp)
    have r := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem sum_scaling {α : Type} (L : List α) (f : α→Nat) (b : Nat) :
    (L.map (fun a=>b*f a)).sum = b*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih,Nat.mul_add]

theorem exists_five_disjoint_alternatives (F : List (List (Fin 13))) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    (mnd : ∀ x : Fin 13,3≤localDegree F x) :
    ∃ a∈F,5≤disjointDegree F a := by
  apply Classical.byContradiction
  intro no
  have cut (a : List (Fin 13)) (ha : a∈F) : F.length-2≤(a.map (localDegree F)).sum := by
    have q := edge_degree_plus_disjoint nd h3 lin ha
    have dq : ¬5≤disjointDegree F a := fun h=>no ⟨a,ha,h⟩
    omega
  have lower := sum_edge_lower F (fun a=>(a.map (localDegree F)).sum) (F.length-2) cut
  rw [local_degree_square_count F h3] at lower
  have rangeLe : ∀ x∈List.finRange 13,
      localDegree F x*localDegree F x+18≤9*localDegree F x := by
    intro x _
    have hl := mnd x
    have hu := degree_at_most_six F nd h3 lin x
    have d : localDegree F x=3 ∨ localDegree F x=4 ∨ localDegree F x=5 ∨ localDegree F x=6 := by omega
    rcases d with e|e|e|e <;> simp [e]
  have upper := sum_le_shift (List.finRange 13) (fun x=>localDegree F x*localDegree F x)
    (fun x=>9*localDegree F x) 18 rangeLe
  rw [List.length_finRange,sum_scaling,degree_sum_exact F h3] at upper
  have ub := list_flatMap_bound (List.finRange 13) (fun x=>F.filter (fun e=>e.contains x)) 6 (by
    intro x _
    rw [←localDegree_filter]
    exact degree_at_most_six F nd h3 lin x)
  have bsum : (List.finRange 13 |>.flatMap (fun x=>F.filter (fun e=>e.contains x))).length =
      ((List.finRange 13).map (localDegree F)).sum := by
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro x _
    exact (localDegree_filter F x).symm
  rw [bsum,degree_sum_exact F h3,List.length_finRange] at ub
  have u : F.length<27 := by omega
  have arith : ∀ n : Fin 27, 27*n.val < n.val*(n.val-2)+234 := by decide
  have c := arith ⟨F.length,u⟩
  change 27*F.length<F.length*(F.length-2)+234 at c
  omega

#print axioms degree_at_most_six
#print axioms edge_degree_plus_disjoint
#print axioms exists_five_disjoint_alternatives
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 6500000

private theorem hit_false_iff (A B : List (Fin 13)) :
    hit A B=false ↔ Disjoint A B := by
  constructor
  · intro h x hx hy
    have p := (overlap_hit A B).mpr ⟨x,hx,hy⟩
    simp [h] at p
  · intro h
    cases p : hit A B
    · rfl
    · obtain ⟨x,hx,hy⟩ := (overlap_hit A B).mp p
      exact False.elim (h x hx hy)

theorem heavy_anchor_exists13 (F : List (List (Fin 13))) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (no : ¬HasThreeMatching F)
    (mnd : ∀ x : Fin 13,3≤localDegree F x) :
    ∃ A∈F,∃ B∈F, Disjoint A B ∧ 4≤(leftOnly F A B).length := by
  obtain ⟨B,hb,dc⟩ := exists_five_disjoint_alternatives F nd h3 lin mnd
  have pos : 0<F.countP (fun a=> !(hit B a)) := by
    change 5≤F.countP (fun a=> !(hit B a)) at dc
    omega
  obtain ⟨A,ha,hh⟩ := List.countP_pos_iff.mp pos
  have h : hit B A=false := by cases e:hit B A <;> simp_all
  have dj := (hit_false_iff B A).mp h
  have dab : Disjoint A B := fun x hx hy=>dj x hy hx
  have bne : B≠[] := fun e=>by have l:=(h3 B hb).1; simp [e] at l
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil B bne
  have BB : hit B B=true := (overlap_hit B B).mpr ⟨x,hx,hx⟩
  let J := (F.erase A).filter (fun a=> !(hit B a))
  have pA := List.perm_cons_erase ha
  have D : disjointDegree F B=J.length+1 := by
    unfold disjointDegree
    rw [pA.countP_eq,List.countP_cons,List.countP_eq_length_filter]
    simp [h,J]
  have memJ (e : List (Fin 13)) : e∈J ↔ e∈F ∧ e≠A ∧ hit B e=false := by
    unfold J
    rw [List.mem_filter,nd.mem_erase_iff]
    cases q:hit B e <;> simp [and_comm]
  have memL (e : List (Fin 13)) : e∈leftOnly F A B ↔
      e∈F ∧ e≠A ∧ e≠B ∧ hit A e=true ∧ hit B e=false := by
    have ndA : (F.erase A).Nodup := nd.erase A
    unfold leftOnly
    rw [List.mem_filter, ndA.mem_erase_iff,nd.mem_erase_iff]
    cases hA:hit A e <;> cases hB:hit B e <;> simp [and_comm,and_assoc]
  have p : List.Perm J (leftOnly F A B) := by
    apply (List.perm_ext_iff_of_nodup ((nd.erase A).filter _) (((nd.erase A).erase B).filter _)).mpr
    intro e
    change e∈J ↔ e∈leftOnly F A B
    rw [memJ,memL]
    constructor
    · rintro ⟨he,eq,abe⟩
      have hABe : hit A e=true := by
        cases t:hit A e
        · exact False.elim (no ⟨A,ha,B,hb,e,he,dab,(hit_false_iff _ _).mp t,(hit_false_iff _ _).mp abe⟩)
        · rfl
      exact ⟨he,eq,fun h=>by subst e; rw [BB] at abe; contradiction,hABe,abe⟩
    · rintro ⟨he,eq,_,_,h⟩
      exact ⟨he,eq,h⟩
  have pc := p.length_eq
  exact ⟨A,ha,B,hb,dab,by omega⟩

#print axioms heavy_anchor_exists13
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 6500000
set_option maxRecDepth 25000

private theorem erase_star_lengths (F : List (List (Fin 13))) (x : Fin 13)
    (h : ∀ e ∈ F, e.length = 3 ∧ x ∈ e) :
    (F.flatMap (fun e => e.erase x)).length = 2*F.length := by
  induction F with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,hm⟩ := h a (by simp)
    have H := ih (fun b hb => h b (by simp [hb]))
    rw [List.flatMap_cons,List.length_append,List.length_erase_of_mem hm,ha,H,List.length_cons,Nat.mul_succ]
    omega

private theorem erase_star_nodup (F : List (List (Fin 13))) (x : Fin 13)
    (nd : F.Nodup) (h : ∀ e ∈ F, e.Nodup ∧ x ∈ e) (lin : Linear F) :
    (F.flatMap (fun e => e.erase x)).Nodup := by
  induction F with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp nd
    have ha := h a (by simp)
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨ha.1.erase x,ih hnd (fun e he => h e (by simp [he]))
      (fun e he f hf => lin e (by simp [he]) f (by simp [hf])),?_⟩
    intro y hy z hz hd
    subst z
    obtain ⟨b,hb,hyb⟩ := List.mem_flatMap.mp hz
    have hbb := h b (by simp [hb])
    have h1 := ha.1.mem_erase_iff.mp hy
    have h2 := hbb.1.mem_erase_iff.mp hyb
    have h' := lin a (by simp) b (by simp [hb]) (fun eq => hna (eq.symm ▸ hb))
      y x h1.2 h2.2 ha.2 hbb.2
    exact h1.1 h'


def rawLink (F : List (List (Fin 13))) (A : List (Fin 13)) (x : Fin 13) : List (List (Fin 13)) :=
  (F.erase A).filter (fun e=>e.contains x)

def exposedLink (F : List (List (Fin 13))) (A : List (Fin 13)) (x : Fin 13) : List (List (Fin 13)) :=
  (rawLink F A x).map (fun e=>e.erase x)

def exposedSupport (F : List (List (Fin 13))) (A : List (Fin 13)) (x : Fin 13) :=
  (exposedLink F A x).flatMap id

private theorem raw_link_mem {F A x e} (nd : F.Nodup) (h : e∈rawLink F A x) :
    e≠A ∧ e∈F ∧ x∈e := by
  obtain ⟨he,hh⟩ := List.mem_filter.mp h
  exact ⟨(nd.mem_erase_iff.mp he).1,(nd.mem_erase_iff.mp he).2,List.contains_iff_mem.mp hh⟩

theorem exposed_link_length (F : List (List (Fin 13))) (A : List (Fin 13)) (x : Fin 13) :
    (exposedLink F A x).length=(rawLink F A x).length := List.length_map _

theorem inc_raw_link {F A x} (ha : A∈F) (hx : x∈A) :
    localDegree F x = (rawLink F A x).length+1 := by
  have p := List.perm_cons_erase ha
  unfold localDegree
  rw [p.countP_eq,List.countP_cons,List.countP_eq_length_filter]
  simp [hx,rawLink]

theorem exposed_petals_outside {F A} (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e)
    (lin : Linear F) (ha : A∈F) {x : Fin 13} (hx : x∈A)
    {e : List (Fin 13)} (he : e∈rawLink F A x) :
    ∀ y∈e.erase x, y∉A := by
  intro y hy ya
  have ff := raw_link_mem nd he
  have hp := (h3 e ff.2.1).2.mem_erase_iff.mp hy
  exact hp.1 (lin e ff.2.1 A ha ff.1 y x hp.2 ya ff.2.2 hx)

theorem exposed_petals_len {F A x} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) :
    ∀ e∈exposedLink F A x,e.length=2 := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have hh := raw_link_mem nd he
  rw [List.length_erase_of_mem hh.2.2,(h3 e hh.2.1).1]

theorem exposed_support_nd {F A x} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) :
    (exposedSupport F A x).Nodup := by
  unfold exposedSupport exposedLink
  rw [List.flatMap_map]
  apply erase_star_nodup _ _ ((nd.erase A).filter _)
  · intro e he
    have hf := raw_link_mem nd he
    exact ⟨(h3 e hf.2.1).2,hf.2.2⟩
  · intro e he f hf
    exact lin e (raw_link_mem nd he).2.1 f (raw_link_mem nd hf).2.1

theorem exposed_support_size {F A x} (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e) :
    (exposedSupport F A x).length=2*(exposedLink F A x).length := by
  unfold exposedSupport exposedLink
  rw [List.flatMap_map,List.length_map]
  apply erase_star_lengths
  intro e he
  have hf := raw_link_mem nd he
  exact ⟨(h3 e hf.2.1).1,hf.2.2⟩

private theorem flatmap_filter {α : Type} (U : List (List α)) (p : α→Bool) :
    (U.flatMap id).filter p = U.flatMap (fun q=>q.filter p) := by
  induction U with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,ih]; rfl

private theorem hit_count_le_trace_length (U : List (List (Fin 13))) (V : List (Fin 13))
    (h : ∀ e∈U,¬Disjoint e V) :
    U.length≤(U.flatMap (fun e=>e.filter (fun x=>V.contains x))).length := by
  induction U with
  | nil => simp
  | cons a as ih =>
    have ov := avoid_or_overlap a V (h a (by simp))
    obtain ⟨x,hx,hV⟩ := ov
    have inside : x∈a.filter (fun x=>V.contains x) :=
      List.mem_filter.mpr ⟨hx,List.contains_iff_mem.mpr hV⟩
    have v := List.length_pos_of_mem inside
    have r := ih (fun e he=>h e (by simp [he]))
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem matching_petals_avoid {U : List (List (Fin 13))} (nd : (U.flatMap id).Nodup)
    (V : List (Fin 13)) (many : V.length<U.length) :
    ∃ e∈U,Disjoint e V := by
  apply Classical.byContradiction
  intro no
  have hh : ∀ e∈U,¬Disjoint e V := fun e he h=>no ⟨e,he,h⟩
  have lb := hit_count_le_trace_length U V hh
  rw [←flatmap_filter] at lb
  have ub := subset_length (nd.filter (fun x=>V.contains x)) (ys:=V) (by
    intro x hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
  omega

#print axioms exposed_support_nd
#print axioms exposed_support_size
#print axioms matching_petals_avoid
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 6500000
set_option maxRecDepth 25000

private theorem raw_facts {F A x e p} (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e)
    (lin : Linear F) (ha : A∈F) (hx : x∈A)
    (he : e∈rawLink F A x) (hp : p=e.erase x) :
    e∈F ∧ (∀ y∈e,y=x ∨ y∈p) ∧ (∀ y∈p,y∉A) := by
  subst p
  have hf := raw_link_mem nd he
  refine ⟨hf.2.1,?_,exposed_petals_outside nd h3 lin ha hx he⟩
  intro y hy
  by_cases eq:y=x
  · exact .inl eq
  · exact .inr ((h3 e hf.2.1).2.mem_erase_iff.mpr ⟨eq,hy⟩)

theorem no_rainbow_petals {F A} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (ha : A∈F) (no : ¬HasThreeMatching F)
    {x y z : Fin 13} (hx : x∈A) (hy : y∈A) (hz : z∈A)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    {p q r : List (Fin 13)}
    (hp : p∈exposedLink F A x) (hq : q∈exposedLink F A y) (hr : r∈exposedLink F A z)
    (pq : Disjoint p q) (pr : Disjoint p r) (qr : Disjoint q r) : False := by
  obtain ⟨P,hP,eP⟩ := List.mem_map.mp hp
  obtain ⟨Q,hQ,eQ⟩ := List.mem_map.mp hq
  obtain ⟨R,hR,eR⟩ := List.mem_map.mp hr
  have dataP := raw_facts nd h3 lin ha hx hP eP.symm
  have dataQ := raw_facts nd h3 lin ha hy hQ eQ.symm
  have dataR := raw_facts nd h3 lin ha hz hR eR.symm
  have aux {a b : Fin 13} (aA : a∈A) (bA : b∈A) (diff : a≠b)
      {E D U V : List (Fin 13)}
      (u : ∀ w∈E,w=a ∨ w∈U) (v : ∀ w∈D,w=b ∨ w∈V)
      (ou : ∀ w∈U,w∉A) (ov : ∀ w∈V,w∉A) (dis : Disjoint U V) :
      Disjoint E D := by
    intro t tE tD
    rcases u t tE with rfl|tU
    · rcases v _ tD with eq|tV
      · exact diff eq
      · exact ov _ tV aA
    · rcases v t tD with rfl|tV
      · exact ou _ tU bA
      · exact dis t tU tV
  exact no ⟨P,dataP.1,Q,dataQ.1,R,dataR.1,
    aux hx hy xy dataP.2.1 dataQ.2.1 dataP.2.2 dataQ.2.2 pq,
    aux hx hz xz dataP.2.1 dataR.2.1 dataP.2.2 dataR.2.2 pr,
    aux hy hz yz dataQ.2.1 dataR.2.1 dataQ.2.2 dataR.2.2 qr⟩

private theorem disjoint_symm {A B : List (Fin 13)} (h : Disjoint A B) : Disjoint B A :=
  fun x hb ha=>h x ha hb

theorem three_large_links_rainbow {F A} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (ha : A∈F) (no : ¬HasThreeMatching F)
    {x y z : Fin 13} (hx : x∈A) (hy : y∈A) (hz : z∈A)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (nx : 1≤(exposedLink F A x).length) (ny : 3≤(exposedLink F A y).length)
    (nz : 5≤(exposedLink F A z).length) : False := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil (exposedLink F A x) (fun h=>by rw [h] at nx; contradiction)
  have lp := exposed_petals_len nd h3 p hp
  have nzq : p.length<(exposedLink F A y).length := by omega
  obtain ⟨q,hq,qp⟩ := matching_petals_avoid (exposed_support_nd nd h3 lin (x:=y) (A:=A)) p nzq
  have lq := exposed_petals_len nd h3 q hq
  have rCut : (p++q).length<(exposedLink F A z).length := by rw [List.length_append,lp,lq]; omega
  obtain ⟨r,hr,rpq⟩ := matching_petals_avoid (exposed_support_nd nd h3 lin (x:=z) (A:=A)) _ rCut
  exact no_rainbow_petals nd h3 lin ha no hx hy hz xy xz yz hp hq hr (disjoint_symm qp)
    (fun a pa ra=>rpq a ra (List.mem_append.mpr (.inl pa)))
    (fun a qa ra=>rpq a ra (List.mem_append.mpr (.inr qa)))

theorem four_link_common_support {F A} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (ha : A∈F) (no : ¬HasThreeMatching F)
    {x y z : Fin 13} (hx : x∈A) (hy : y∈A) (hz : z∈A)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ny : 3≤(exposedLink F A y).length) (nz : 4≤(exposedLink F A z).length) :
    exposedSupport F A x ⊆ exposedSupport F A z := by
  intro u hu
  apply Classical.byContradiction
  intro notz
  obtain ⟨p,hp,up⟩ := List.mem_flatMap.mp hu
  have lp := exposed_petals_len nd h3 p hp
  have qCut : p.length<(exposedLink F A y).length := by omega
  obtain ⟨q,hq,qp⟩ := matching_petals_avoid (exposed_support_nd nd h3 lin (x:=y) (A:=A)) p qCut
  have lq := exposed_petals_len nd h3 q hq
  let V := (p++q).erase u
  have uv : u∈p++q := List.mem_append.mpr (.inl up)
  have vlen : V.length=3 := by
    unfold V
    rw [List.length_erase_of_mem uv,List.length_append,lp,lq]
  have rCut : V.length<(exposedLink F A z).length := by omega
  obtain ⟨r,hr,rv⟩ := matching_petals_avoid (exposed_support_nd nd h3 lin (x:=z) (A:=A)) V rCut
  have h : Disjoint r (p++q) := by
    intro a ra pav
    by_cases e:a=u
    · subst a
      exact notz (List.mem_flatMap.mpr ⟨r,hr,ra⟩)
    · exact rv a ra ((List.mem_erase_of_ne e).mpr pav)
  exact no_rainbow_petals nd h3 lin ha no hx hy hz xy xz yz hp hq hr (disjoint_symm qp)
    (fun a pa ra=>h a ra (List.mem_append.mpr (.inl pa)))
    (fun a qa ra=>h a ra (List.mem_append.mpr (.inr qa)))

#print axioms no_rainbow_petals
#print axioms three_large_links_rainbow
#print axioms four_link_common_support
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 7500000
set_option maxRecDepth 28000

private theorem list_triple_outcomes {A : List (Fin 13)} (h : A.length=3) :
    ∃ x y z : Fin 13, A=[x,y,z] := by
  cases A with
  | nil => simp at h
  | cons x T =>
    cases T with
    | nil => simp at h
    | cons y T =>
      cases T with
      | nil => simp at h
      | cons z T =>
        change T.length+1+1+1=3 at h
        have q : T.length=0 := by omega
        have t : T=[] := List.length_eq_zero_iff.mp q
        exact ⟨x,y,z,by rw [t]⟩

theorem exterior_degree_sum_lower {F A} (hA : NTriple A)
    (mnd : ∀ x : Fin 13,3≤localDegree F x)
    (h3 : ∀ e∈F,NTriple e) :
    30 + (A.map (localDegree F)).sum ≤ 3*F.length := by
  let U := List.finRange 13
  let O := U.filter (fun a=> !A.contains a)
  have ndO : O.Nodup := (List.nodup_finRange _).filter _
  have ndAO : (A++O).Nodup := by
    refine List.nodup_append.mpr ⟨hA.2,ndO,?_⟩
    intro x hx y hy e
    subst y
    have nf := (List.mem_filter.mp hy).2
    simp [hx] at nf
  have pf : List.Perm (A++O) U := by
    apply (List.perm_ext_iff_of_nodup ndAO (List.nodup_finRange _)).mpr
    intro x
    by_cases hx:x∈A <;> simp [U,O,hx]
  have olen : O.length=10 := by
    have q := pf.length_eq
    simp only [U,List.length_append,List.length_finRange,hA.1] at q
    omega
  have d := list_sum_lower_of_each O (localDegree F) 3 (fun i _=>mnd i)
  rw [olen] at d
  have n := perm_nat_sum (pf.map (localDegree F))
  rw [List.map_append,List.sum_append,degree_sum_exact F h3] at n
  omega

theorem every_edge_three_disjoint_alternatives {F A} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (ha : A∈F)
    (no : ¬HasThreeMatching F) (mnd : ∀ x : Fin 13,3≤localDegree F x) :
    3≤disjointDegree F A := by
  apply Classical.byContradiction
  intro nc
  have cc : disjointDegree F A<3 := by omega
  obtain ⟨x,y,z,eA⟩ := list_triple_outcomes (h3 A ha).1
  subst A
  let A := [x,y,z]
  have isA := h3 A ha
  have hx : x∈A := by simp [A]
  have hy : y∈A := by simp [A]
  have hz : z∈A := by simp [A]
  have ndd : List.Nodup [x,y,z] := isA.2
  have xy : x≠y := fun h=> (List.nodup_cons.mp ndd).1 (by simp [h])
  have xz : x≠z := fun h=> (List.nodup_cons.mp ndd).1 (by simp [h])
  have yz : y≠z := fun h=> (List.nodup_cons.mp (List.nodup_cons.mp ndd).2).1 (by simp [h])
  let s := fun u => (exposedLink F A u).length
  have m (u : Fin 13) (hu : u∈A) : localDegree F u=s u+1 :=
    (inc_raw_link ha hu).trans (by unfold s; rw [exposed_link_length])
  have sCap (u : Fin 13) (hu : u∈A) : s u≤5 := by
    have h := degree_at_most_six F nd h3 lin u
    have q := m u hu
    omega
  have sFloor (u : Fin 13) (hu : u∈A) : 2≤s u := by
    have h := mnd u
    have q := m u hu
    omega
  have outer := exterior_degree_sum_lower isA mnd h3
  have eq := edge_degree_plus_disjoint nd h3 lin ha
  change disjointDegree F A <3 at cc
  change (A.map (localDegree F)).sum + disjointDegree F A=F.length+2 at eq
  have X : (A.map (localDegree F)).sum = (s x+1)+(s y+1)+(s z+1) := by
    simp only [A,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,m x hx,m y hy,m z hz]
    omega
  rw [X] at outer eq
  have sLower : 12≤s x+s y+s z := by omega
  have no5 {u v w : Fin 13} (hu : u∈A) (hv : v∈A) (hw : w∈A)
      (uv : u≠v) (uw : u≠w) (vw : v≠w) (total : 12≤s u+s v+s w) :
      s w≤4 := by
    apply Classical.byContradiction
    intro stop
    have g : 5≤s w := by omega
    have k := sCap w hw
    have lv := sFloor v hv
    have lu := sFloor u hu
    by_cases vn : 3≤s v
    · exact three_large_links_rainbow nd h3 lin ha no hu hv hw uv uw vw (show 1≤s u by omega) vn g
    · have un : 3≤s u := by omega
      exact three_large_links_rainbow nd h3 lin ha no hv hu hw uv.symm vw uw (show 1≤s v by omega) un g
  have s0 := no5 hy hz hx yz xy.symm xz.symm (by omega)
  have s1 := no5 hx hz hy xz xy yz.symm (by omega)
  have s2 := no5 hx hy hz xy xz yz sLower
  have sx : s x=4 := by omega
  have sy : s y=4 := by omega
  have sz : s z=4 := by omega
  have yx := four_link_common_support nd h3 lin ha no hy hz hx yz xy.symm xz.symm
    (show 3≤s z by omega) (show 4≤s x by omega)
  have zx := four_link_common_support nd h3 lin ha no hz hy hx yz.symm xz.symm xy.symm
    (show 3≤s y by omega) (show 4≤s x by omega)
  have abs (t : Fin 13) (h : t∈exposedSupport F A x) : t∉A := by
    obtain ⟨p,hp,hp'⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact exposed_petals_outside nd h3 lin ha hx he t hp'
  let O := (List.finRange 13).filter (fun t=> !A.contains t)
  have olen : O.length=10 := by
    have p : List.Perm ((List.finRange 13).filter (fun t=>A.contains t)) A := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) isA.2).mpr
      simp
    have sz := p.length_eq
    rw [isA.1] at sz
    have cr := count_complement (List.finRange 13) (fun t=>A.contains t)
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,sz,List.length_finRange] at cr
    change 3+O.length=13 at cr
    omega
  have len : (exposedSupport F A x).length=8 := by rw [exposed_support_size nd h3]; exact congrArg (2*·) sx
  have Oset : ∃ u∈O,u∉exposedSupport F A x := by
    apply Classical.byContradiction
    intro not
    have ss : O⊆exposedSupport F A x := fun {_} h=>Classical.byContradiction (fun n=>not ⟨_,h,n⟩)
    have cl := subset_length ((List.nodup_finRange _).filter (fun t=> !A.contains t)) ss
    change O.length≤_ at cl
    rw [olen,len] at cl
    contradiction
  obtain ⟨w,ow,nw⟩ := Oset
  have noA : w∉A := by
    have s := (List.mem_filter.mp ow).2
    simpa using s
  have force (e : List (Fin 13)) (he : e∈F) (we : w∈e) : hit A e=false := by
    cases c:hit A e
    · rfl
    · obtain ⟨a,ha',ae⟩ := (overlap_hit A e).mp c
      have neq : e≠A := fun h=>noA (h ▸ we)
      have raw : e∈rawLink F A a :=
        List.mem_filter.mpr ⟨nd.mem_erase_iff.mpr ⟨neq,he⟩,List.contains_iff_mem.mpr ae⟩
      have erased : w∈e.erase a := (h3 e he).2.mem_erase_iff.mpr ⟨fun eq=>noA (eq.symm ▸ ha'),we⟩
      have all : w∈exposedSupport F A a :=
        List.mem_flatMap.mpr ⟨e.erase a,List.mem_map.mpr ⟨e,raw,rfl⟩,erased⟩
      have t : a=x ∨ a=y ∨ a=z := by simpa [A] using ha'
      rcases t with rfl|rfl|rfl
      · exact False.elim (nw all)
      · exact False.elim (nw (yx all))
      · exact False.elim (nw (zx all))
  have sub : F.filter (fun e=>e.contains w) ⊆ F.filter (fun e=> !(hit A e)) := by
    intro e he
    obtain ⟨hf,hwe⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨hf,by simp [force e hf (List.contains_iff_mem.mp hwe)]⟩
  have q := subset_length (nd.filter (fun e=>e.contains w)) sub
  rw [←localDegree_filter,←List.countP_eq_length_filter] at q
  change localDegree F w≤disjointDegree F A at q
  have d := mnd w
  omega

#print axioms exterior_degree_sum_lower
#print axioms every_edge_three_disjoint_alternatives
end OML.ShanR9A0
namespace OML.ShanR9A0
open List

theorem side_len_disjoint_degree {F : List (List (Fin 13))} {A B : List (Fin 13)} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (no : ¬HasThreeMatching F) (ha : A∈F) (hb : B∈F)
    (dab : Disjoint A B) :
    disjointDegree F B = (leftOnly F A B).length+1 := by
  have h := (hit_false_iff B A).mpr (fun y hy hx=>dab y hx hy)
  have bne : B≠[] := fun e=>by have l:=(h3 B hb).1; simp [e] at l
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil B bne
  have BB : hit B B=true := (overlap_hit B B).mpr ⟨x,hx,hx⟩
  let J := (F.erase A).filter (fun a=> !(hit B a))
  have pA := List.perm_cons_erase ha
  have D : disjointDegree F B=J.length+1 := by
    unfold disjointDegree
    rw [pA.countP_eq,List.countP_cons,List.countP_eq_length_filter]
    simp [h,J]
  have memJ (e : List (Fin 13)) : e∈J ↔ e∈F ∧ e≠A ∧ hit B e=false := by
    unfold J
    rw [List.mem_filter,nd.mem_erase_iff]
    cases q:hit B e <;> simp [and_comm]
  have memL (e : List (Fin 13)) : e∈leftOnly F A B ↔
      e∈F ∧ e≠A ∧ e≠B ∧ hit A e=true ∧ hit B e=false := by
    have ndA : (F.erase A).Nodup := nd.erase A
    unfold leftOnly
    rw [List.mem_filter, ndA.mem_erase_iff,nd.mem_erase_iff]
    cases hA:hit A e <;> cases hB:hit B e <;> simp [and_comm,and_assoc,and_left_comm]
  have p : List.Perm J (leftOnly F A B) := by
    apply (List.perm_ext_iff_of_nodup ((nd.erase A).filter _) (((nd.erase A).erase B).filter _)).mpr
    intro e
    change e∈J ↔ e∈leftOnly F A B
    rw [memJ,memL]
    constructor
    · rintro ⟨he,eq,abe⟩
      have hABe : hit A e=true := by
        cases t:hit A e
        · exact False.elim (no ⟨A,ha,B,hb,e,he,dab,(hit_false_iff _ _).mp t,(hit_false_iff _ _).mp abe⟩)
        · rfl
      exact ⟨he,eq,fun h=>by subst e; rw [BB] at abe; contradiction,hABe,abe⟩
    · rintro ⟨he,eq,_,_,h⟩
      exact ⟨he,eq,h⟩
  rw [p.length_eq] at D
  exact D

end OML.ShanR9A0
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

def ixKeys : List (Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => (i,j)

def slotChoices (A B : Group) (q : Fin 3 × Fin 3) : List Nat :=
  ((List.finRange 7).filter (fun w=>(avail A B q.1 q.2).testBit w.val)).map (mixedMask q.1 q.2)

def maskOfMixed (T : Mixed) : Nat := mixedMask T.1 T.2.1 T.2.2

theorem slotList_eq (A B : Group) : slotList A B = ixKeys.map (slotChoices A B) := by
  unfold ixKeys slotList
  simp [slotChoices,List.map_flatMap,List.map_map,Function.comp_def]

theorem mixed_mask_of_slot (A B : Group) (t : Mixed)
    (h : (avail A B t.1 t.2.1).testBit t.2.2.val=true) :
    maskOfMixed t∈slotChoices A B (AB t) := by
  exact List.mem_map.mpr ⟨t.2.2,List.mem_filter.mpr ⟨List.mem_finRange _,h⟩,rfl⟩

private theorem pick_by_keys (A B : Group) (J : List (Fin 3 × Fin 3)) (T : List Mixed)
    (nJ : J.Nodup) (nt : (T.map AB).Nodup)
    (tj : ∀ t∈T,AB t∈J) (adm : ∀ t∈T,maskOfMixed t∈slotChoices A B (AB t)) :
    ∃ U, Pick13 (J.map (slotChoices A B)) U ∧ List.Perm U (T.map maskOfMixed) := by
  induction J generalizing T with
  | nil =>
    have h : T=[] := List.eq_nil_iff_forall_not_mem.mpr (fun t ht => (List.not_mem_nil (tj t ht)).elim)
    subst T
    exact ⟨[],.nil,.nil⟩
  | cons a as ih =>
    obtain ⟨_na,nas⟩ := List.nodup_cons.mp nJ
    by_cases one : ∃ t∈T,AB t=a
    · obtain ⟨t,ht,eq⟩ := one
      have P := List.perm_cons_erase ht
      have nd' := (P.map AB).nodup nt
      have nkey : AB t∉(T.erase t).map AB := (List.nodup_cons.mp nd').1
      have nrem : ((T.erase t).map AB).Nodup := (List.nodup_cons.mp nd').2
      have rk (u : Mixed) (hu : u∈T.erase t) : AB u∈as := by
        have hk := tj u (List.mem_of_mem_erase hu)
        exact (List.mem_cons.mp hk).resolve_left
          (fun h=>nkey (List.mem_map.mpr ⟨u,hu,h.trans eq.symm⟩))
      obtain ⟨U,pU,pr⟩ := ih (T.erase t) nas nrem rk (fun u hu=>adm u (List.mem_of_mem_erase hu))
      have h := adm t ht
      rw [eq] at h
      exact ⟨maskOfMixed t::U,.take h pU,(List.Perm.cons _ pr).trans (P.symm.map maskOfMixed)⟩
    · obtain ⟨U,pU,pr⟩ := ih T nas nt (fun t ht=>
        (List.mem_cons.mp (tj t ht)).resolve_left (fun h=>one ⟨t,ht,h⟩)) adm
      exact ⟨U,.skip pU,pr⟩

theorem mixed_as_pick (A B : Group) (T : List Mixed) (nt : (T.map AB).Nodup)
    (adm : ∀ t∈T,(avail A B t.1 t.2.1).testBit t.2.2.val=true) :
    ∃ U,Pick13 (slotList A B) U ∧ List.Perm U (T.map maskOfMixed) := by
  have nJ : ixKeys.Nodup := by decide
  have all (t : Mixed) : AB t∈ixKeys :=
    List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2.1,List.mem_finRange _,rfl⟩⟩
  rw [slotList_eq]
  exact pick_by_keys A B ixKeys T nJ nt (fun t _=>all t) (fun t ht=>mixed_mask_of_slot A B t (adm t ht))

#print axioms mixed_as_pick
end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 6500000
set_option maxRecDepth 25000

private theorem eq_code_from_low {φ : Fin 13→Fin 13} {e : List (Fin 13)} {m : Nat}
    (low : ∀ i : Fin 13,m.testBit i.val=true ↔ φ i∈e)
    (high : ∀ i≥13,m.testBit i=false) : codeMask φ e=m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<13
  · let j : Fin 13 := ⟨i,h⟩
    have k := (code_bit_iff φ e j).trans (low j).symm
    change (codeMask φ e).testBit i=true ↔ m.testBit i=true at k
    cases a:(codeMask φ e).testBit i <;> cases b:m.testBit i <;> simp_all
  · rw [code_high_zero _ _ (by omega),high _ (by omega)]

private theorem singleton_high {u i : Nat} (h : u<i) : (singleton u).testBit i=false := by
  cases e : (singleton u).testBit i
  · rfl
  · have c := singleton_bit u i |>.mp e
    omega

theorem code_anchors {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A) (d : Disjoint A B) :
    codeMask (coordinate L R) A=7 ∧ codeMask (coordinate L R) B=56 := by
  have lax (i : Fin 3) : L.label i∈A := (L.member_iff _).mpr ⟨i,rfl⟩
  have rbx (i : Fin 3) : R.label i∈B := (R.member_iff _).mpr ⟨i,rfl⟩
  have aMask : ∀ i : Fin 13, (7:Nat).testBit i.val=true ↔ i.val<3 := by decide
  have bMask : ∀ i : Fin 13, (56:Nat).testBit i.val=true ↔ 3≤i.val ∧ i.val<6 := by decide
  constructor
  · apply eq_code_from_low
    · intro i
      rw [aMask]
      rcases coordinate_cases i with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
      · rw [coordL]; exact ⟨fun _=>lax i,fun _=>i.isLt⟩
      · rw [coordR]
        exact ⟨fun h=>False.elim (by change 3+i.val<3 at h; omega),
          fun h=>False.elim (d _ h (rbx i))⟩
      · rw [coordW]
        exact ⟨fun h=>False.elim (by change 6+i.val<3 at h; omega),
          fun h=>False.elim ((coord_out K i).1 h)⟩
    · intro i h
      have t := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤i by omega)
      exact Nat.testBit_lt_two_pow (by omega)
  · apply eq_code_from_low
    · intro i
      rw [bMask]
      rcases coordinate_cases i with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
      · rw [coordL]
        exact ⟨fun h=>False.elim (by have e := i.isLt; have b:=h.1; change 3≤i.val at b; omega),
          fun h=>False.elim (d _ (lax i) h)⟩
      · rw [coordR]
        exact ⟨fun _=>rbx i,fun _=>⟨by change 3≤3+i.val; omega,
          by change 3+i.val<6; have hi:=i.isLt; omega⟩⟩
      · rw [coordW]
        exact ⟨fun h=>False.elim (by have b:=h.2; change 6+i.val<6 at b; omega),
          fun h=>False.elim ((coord_out K i).2 h)⟩
    · intro i h
      have t := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤i by omega)
      exact Nat.testBit_lt_two_pow (by omega)

theorem code_mixed {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    {e : List (Fin 13)} (t : Mixed)
    (h : ∀ x, x∈e ↔ x=L.label t.1 ∨ x=R.label t.2.1 ∨ x=K.outletAt t.2.2)
    (d : Disjoint A B) : codeMask (coordinate L R) e=maskOfMixed t := by
  apply eq_code_from_low
  · intro k
    let i:=toL t.1
    let j:=toR t.2.1
    let w:=toW t.2.2
    have lc : coordinate L R i = L.label t.1 := coordL L R t.1
    have rc : coordinate L R j = R.label t.2.1 := coordR L R t.2.1
    have wc : coordinate L R w = K.outletAt t.2.2 := coordW L R t.2.2
    rw [h,←lc,←rc,←wc]
    change ((singleton i.val ||| singleton j.val ||| singleton w.val).testBit k.val=true) ↔ _
    rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,singleton_bit,singleton_bit,singleton_bit]
    constructor
    · rintro ((e|e)|e)
      · exact .inl (congrArg (coordinate L R) (Fin.ext e))
      · exact .inr (.inl (congrArg (coordinate L R) (Fin.ext e)))
      · exact .inr (.inr (congrArg (coordinate L R) (Fin.ext e)))
    · rintro (e|e|e)
      · exact .inl (.inl (congrArg Fin.val (coord_inj L R d _ _ e)))
      · exact .inl (.inr (congrArg Fin.val (coord_inj L R d _ _ e)))
      · exact .inr (congrArg Fin.val (coord_inj L R d _ _ e))
  · intro k hi
    have a := t.1.isLt
    have b := t.2.1.isLt
    have c := t.2.2.isLt
    change (singleton t.1.val ||| singleton (3+t.2.1.val) ||| singleton (6+t.2.2.val)).testBit k=false
    rw [Nat.testBit_or,Nat.testBit_or,singleton_high (by omega),singleton_high (by omega),singleton_high (by omega)]
    rfl

private theorem star_mask_under128 {F A B K U V} (S : @CodedSide F A B K U V)
    {i : Fin 3} {p : Nat} (hp : p∈(S.enc i).masks) : p<128 := by
  have table : stars.all (fun s=>s.all (fun p=>Nat.blt p 128)) = true := by decide
  exact Nat.blt_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp table _ (S.enc i).catalogued) _ hp)

private theorem shift_mask_high {p i : Nat} (hp : p<128) (hi : 13≤i) :
    (p<<<6).testBit i=false := by
  rw [Nat.testBit_shiftLeft]
  have k := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤i-6 by omega)
  rw [Nat.testBit_lt_two_pow (by omega : p<2^(i-6)),Bool.and_false]

#print axioms code_anchors
#print axioms code_mixed
end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 6500000
set_option maxRecDepth 26000

private theorem center_restricted {F U V x e} (nd : F.Nodup) (lin : Linear F)
    (hU : U∈F) (hx : x∈U) (he : e∈centerLinks F U V x) :
    (∀ y∈U,y∈e ↔ y=x) ∧ ∀ y∈V,y∉e := by
  obtain ⟨hh,hitX⟩ := List.mem_filter.mp he
  obtain ⟨er,hits⟩ := List.mem_filter.mp hh
  have xv := List.contains_iff_mem.mp hitX
  have d := nd.mem_erase_iff.mp (List.mem_of_mem_erase er)
  have hv : hit V e=false := by
    change (hit U e && !hit V e)=true at hits
    cases q:hit V e <;> simp_all
  refine ⟨fun y hy=>⟨fun hz=>lin e d.2 U hU d.1 y x hz hy xv hx,
    fun eq=>eq.symm ▸ xv⟩,?_⟩
  intro y hy ye
  have ff : hit V e=true := List.any_eq_true.mpr ⟨y,ye,List.contains_iff_mem.mpr hy⟩
  simp [hv] at ff

private theorem code_left_link {F A B K} (L : @CodedSide F A B K A B)
    (R : @CodedSide F A B K B A) (nd : F.Nodup) (lin : Linear F) (ha : A∈F)
    (i : Fin 3) {e p} (he : e∈centerLinks F A B (L.label i))
    (hp : p∈(L.enc i).masks) (linked : LinkedMask K.outletAt p e) :
    codeMask (coordinate L R) e = singleton i.val ||| (p<<<6) := by
  have fact := center_restricted nd lin ha ((L.member_iff _).mpr ⟨i,rfl⟩) he
  apply eq_code_from_low
  · intro k
    rcases coordinate_cases k with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    · have d : ¬6≤j.val := by have b:=j.isLt; omega
      change ((singleton i.val ||| (p<<<6)).testBit j.val=true) ↔ _
      rw [coordL,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,singleton_bit,
        fact.1 _ ((L.member_iff _).mpr ⟨j,rfl⟩)]
      simp only [d,decide_false,Bool.false_and,Bool.false_eq_true,or_false]
      exact ⟨fun eq=>congrArg L.label (Fin.ext eq),fun eq=>congrArg Fin.val (L.injective _ _ eq)⟩
    · have d : ¬6≤3+j.val := by have b:=j.isLt; omega
      have sj : (singleton i.val).testBit (3+j.val)=false := singleton_high (by have b:=i.isLt; omega)
      change ((singleton i.val ||| (p<<<6)).testBit (3+j.val)=true) ↔ _
      rw [coordR,Nat.testBit_or,Nat.testBit_shiftLeft,sj]
      simp only [d,decide_false,Bool.false_and,Bool.or_false,Bool.false_eq_true]
      exact ⟨False.elim,fun h=>fact.2 _ ((R.member_iff _).mpr ⟨j,rfl⟩) h⟩
    · have d : 6≤6+j.val := by omega
      have sj : (singleton i.val).testBit (6+j.val)=false := singleton_high (by have b:=i.isLt; omega)
      change ((singleton i.val ||| (p<<<6)).testBit (6+j.val)=true) ↔ _
      rw [coordW,Nat.testBit_or,Nat.testBit_shiftLeft,sj]
      simpa [d] using linked j
  · intro j hj
    have qi := i.isLt
    rw [Nat.testBit_or,singleton_high (by omega),shift_mask_high (star_mask_under128 L hp) hj]
    rfl

private theorem code_right_link {F A B K} (L : @CodedSide F A B K A B)
    (R : @CodedSide F A B K B A) (nd : F.Nodup) (lin : Linear F) (hb : B∈F)
    (i : Fin 3) {e p} (he : e∈centerLinks F B A (R.label i))
    (hp : p∈(R.enc i).masks) (linked : LinkedMask K.outletAt p e) :
    codeMask (coordinate L R) e = singleton (3+i.val) ||| (p<<<6) := by
  have fact := center_restricted nd lin hb ((R.member_iff _).mpr ⟨i,rfl⟩) he
  apply eq_code_from_low
  · intro k
    rcases coordinate_cases k with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    · have d : ¬6≤j.val := by have b:=j.isLt; omega
      have sj : (singleton (3+i.val)).testBit j.val=false := by
        cases z:(singleton (3+i.val)).testBit j.val
        · rfl
        · have eq := (singleton_bit _ _).mp z
          have ji := j.isLt
          omega
      change ((singleton (3+i.val) ||| (p<<<6)).testBit j.val=true) ↔ _
      rw [coordL,Nat.testBit_or,Nat.testBit_shiftLeft,sj]
      simp only [d,decide_false,Bool.false_and,Bool.or_false,Bool.false_eq_true]
      exact ⟨False.elim,fun h=>fact.2 _ ((L.member_iff _).mpr ⟨j,rfl⟩) h⟩
    · have d : ¬6≤3+j.val := by have b:=j.isLt; omega
      change ((singleton (3+i.val) ||| (p<<<6)).testBit (3+j.val)=true) ↔ _
      rw [coordR,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,singleton_bit,
        fact.1 _ ((R.member_iff _).mpr ⟨j,rfl⟩)]
      simp only [d,decide_false,Bool.false_and,Bool.false_eq_true,or_false]
      exact ⟨fun eq=>congrArg R.label (Fin.ext (by omega)),fun eq=>congrArg (fun t : Fin 3=>3+t.val) (R.injective _ _ eq)⟩
    · have d : 6≤6+j.val := by omega
      have sj : (singleton (3+i.val)).testBit (6+j.val)=false := singleton_high (by have b:=i.isLt; omega)
      change ((singleton (3+i.val) ||| (p<<<6)).testBit (6+j.val)=true) ↔ _
      rw [coordW,Nat.testBit_or,Nat.testBit_shiftLeft,sj]
      simpa [d] using linked j
  · intro j hj
    have qi := i.isLt
    rw [Nat.testBit_or,singleton_high (by omega),shift_mask_high (star_mask_under128 R hp) hj]
    rfl

#print axioms code_left_link
#print axioms code_right_link
end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 6500000
set_option maxRecDepth 26000

private theorem perm_of_length_nd_subset {α : Type} [BEq α] [LawfulBEq α]
    {L R : List α} (nd : L.Nodup) (sub : L⊆R) (len : L.length=R.length) :
    List.Perm L R := by
  induction L generalizing R with
  | nil =>
    rw [List.length_nil] at len
    rw [List.length_eq_zero_iff.mp len.symm]
  | cons a as ih =>
    obtain ⟨na,ns⟩ := List.nodup_cons.mp nd
    have ar : a∈R := sub List.mem_cons_self
    have sr : as⊆ R.erase a := by
      intro b hb
      have e : b≠a := fun h=>by subst b; exact na hb
      exact (List.mem_erase_of_ne e).mpr (sub (List.mem_cons.mpr (.inr hb)))
    have len' : as.length=(R.erase a).length := by
      rw [List.length_erase_of_mem ar]
      simp only [List.length_cons] at len
      omega
    exact (List.Perm.cons a (ih ns sr len')).trans (List.perm_cons_erase ar).symm

private theorem mask_mixed_bits (t : Mixed) (i : Nat) :
    (maskOfMixed t).testBit i=true ↔ i=t.1.val ∨ i=3+t.2.1.val ∨ i=6+t.2.2.val := by
  unfold maskOfMixed mixedMask
  rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,singleton_bit,singleton_bit,singleton_bit]
  exact or_assoc

private theorem mask_mixed_inj (t u : Mixed) (e : maskOfMixed t=maskOfMixed u) : t=u := by
  have t1 := t.1.isLt
  have t2 := t.2.1.isLt
  have u1 := u.1.isLt
  have u2 := u.2.1.isLt
  have p (i : Nat) (h : i=t.1.val ∨ i=3+t.2.1.val ∨ i=6+t.2.2.val) :
      i=u.1.val ∨ i=3+u.2.1.val ∨ i=6+u.2.2.val := by
    have k := (mask_mixed_bits t i).mpr h
    rw [e] at k
    exact (mask_mixed_bits u i).mp k
  have x : t.1=u.1 := by
    apply Fin.ext
    have g := p t.1.val (.inl rfl)
    rcases g with a|a|a <;> omega
  have y : t.2.1=u.2.1 := by
    apply Fin.ext
    have g := p (3+t.2.1.val) (.inr (.inl rfl))
    rcases g with a|a|a <;> omega
  have z : t.2.2=u.2.2 := by
    apply Fin.ext
    have g := p (6+t.2.2.val) (.inr (.inr rfl))
    rcases g with a|a|a <;> omega
  exact Prod.ext x (Prod.ext y z)

theorem mixed_mask_permutation {F A B K}
    (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (d : Disjoint A B) (T : List Mixed)
    (nAB : (T.map AB).Nodup)
    (count : T.length=(bothHits F A B).length)
    (real : ∀ t∈T,∃ e∈bothHits F A B,∀ x, x∈e ↔
        x=L.label t.1 ∨ x=R.label t.2.1 ∨ x=K.outletAt t.2.2) :
    List.Perm (T.map maskOfMixed) ((bothHits F A B).map (codeMask (coordinate L R))) := by
  have nt : T.Nodup := (List.pairwise_map.mp nAB).imp (fun h e=>h (congrArg AB e))
  have nm : (T.map maskOfMixed).Nodup := List.pairwise_map.mpr (nt.imp (fun h e=>h (mask_mixed_inj _ _ e)))
  apply perm_of_length_nd_subset nm
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    obtain ⟨e,he,hm⟩ := real t ht
    exact List.mem_map.mpr ⟨e,he,code_mixed L R t hm d⟩
  · simpa only [List.length_map] using count

private theorem sideBlocks_length (A : Group) (i : Nat) : (sideBlocks A i).length=size A := by
  unfold sideBlocks size
  rw [List.length_flatMap]
  simp only [List.length_map]
  have h : List.finRange 3 = [0,1,2] := by decide
  rw [h]
  change (A.1.length+(A.2.1.length+(A.2.2.length+0)))=_
  omega

theorem left_code_member {F A B K} (L : @CodedSide F A B K A B)
    (R : @CodedSide F A B K B A) (nd : F.Nodup) (lin : Linear F) (ha : A∈F)
    {e : List (Fin 13)} (he : e∈leftOnly F A B) :
    codeMask (coordinate L R) e∈sideBlocks L.group 0 := by
  obtain ⟨_,h⟩ := List.mem_filter.mp he
  have hA : hit A e=true := (Bool.and_eq_true _ _).mp h |>.1
  obtain ⟨a,ae,aa⟩ := List.any_eq_true.mp hA
  obtain ⟨i,hi⟩ := (L.member_iff _).mp (List.contains_iff_mem.mp aa)
  have c : e∈centerLinks F A B (L.label i) := List.mem_filter.mpr
    ⟨he,List.contains_iff_mem.mpr (hi.symm ▸ ae)⟩
  obtain ⟨p,hp,link⟩ := (L.enc i).complete e c
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  rw [L.star_eq]
  exact List.mem_map.mpr ⟨p,hp,by simpa using (code_left_link L R nd lin ha i c hp link).symm⟩

theorem right_code_member {F A B K} (L : @CodedSide F A B K A B)
    (R : @CodedSide F A B K B A) (nd : F.Nodup) (lin : Linear F) (hb : B∈F)
    {e : List (Fin 13)} (he : e∈leftOnly F B A) :
    codeMask (coordinate L R) e∈sideBlocks R.group 3 := by
  obtain ⟨_,h⟩ := List.mem_filter.mp he
  have hA : hit B e=true := (Bool.and_eq_true _ _).mp h |>.1
  obtain ⟨a,ae,aa⟩ := List.any_eq_true.mp hA
  obtain ⟨i,hi⟩ := (R.member_iff _).mp (List.contains_iff_mem.mp aa)
  have c : e∈centerLinks F B A (R.label i) := List.mem_filter.mpr
    ⟨he,List.contains_iff_mem.mpr (hi.symm ▸ ae)⟩
  obtain ⟨p,hp,link⟩ := (R.enc i).complete e c
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  rw [R.star_eq]
  exact List.mem_map.mpr ⟨p,hp,(code_right_link L R nd lin hb i c hp link).symm⟩

#print axioms mixed_mask_permutation
#print axioms left_code_member
#print axioms right_code_member
end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 7500000
set_option maxRecDepth 30000

theorem all_code_permutation {F A B K} (L : @CodedSide F A B K A B)
    (R : @CodedSide F A B K B A) (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e)
    (lin : Linear F) (ha : A∈F) (hb : B∈F) (d : Disjoint A B) (no3 : ¬HasThreeMatching F)
    {S : List Nat} (pM : List.Perm S ((bothHits F A B).map (codeMask (coordinate L R)))) :
    List.Perm (F.map (codeMask (coordinate L R))) (S ++ fixed13 L.group R.group) := by
  apply perm_of_length_nd_subset (codeMap_nd nd h3 lin _ (coord_surj L R))
  · intro m hm
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    by_cases a:e=A
    · subst e
      rw [(code_anchors L R d).1]
      exact List.mem_append.mpr (.inr (by simp [fixed13]))
    · by_cases b:e=B
      · subst e
        rw [(code_anchors L R d).2]
        exact List.mem_append.mpr (.inr (by simp [fixed13]))
      · have ga : e∈F.erase A := nd.mem_erase_iff.mpr ⟨a,he⟩
        have ndA : (F.erase A).Nodup := nd.erase A
        have gb : e∈(F.erase A).erase B := ndA.mem_erase_iff.mpr ⟨b,ga⟩
        cases hA : hit A e <;> cases hB : hit B e
        · have dA : Disjoint A e := by
            intro x hx he
            have p : hit A e=true := List.any_eq_true.mpr ⟨x,he,List.contains_iff_mem.mpr hx⟩
            simp [hA] at p
          have dB : Disjoint B e := by
            intro x hx he
            have p : hit B e=true := List.any_eq_true.mpr ⟨x,he,List.contains_iff_mem.mpr hx⟩
            simp [hB] at p
          exact False.elim (no3 ⟨A,ha,B,hb,e,he,d,dA,dB⟩)
        · have he' : e∈leftOnly F B A := by
            rw [swap_left_only]
            exact List.mem_filter.mpr ⟨gb,by simp [hA,hB]⟩
          exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (right_code_member L R nd lin hb he'))))
        · have he' : e∈leftOnly F A B := List.mem_filter.mpr ⟨gb,by simp [hA,hB]⟩
          exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
            (List.mem_append.mpr (.inr (left_code_member L R nd lin ha he'))))))
        · have he' : e∈bothHits F A B := List.mem_filter.mpr ⟨gb,by simp [hA,hB]⟩
          exact List.mem_append.mpr (.inl (pM.symm.subset (List.mem_map.mpr ⟨e,he',rfl⟩)))
  · have pt := pM.length_eq
    simp only [List.length_map] at pt
    rw [List.length_map,List.length_append,pt]
    unfold fixed13
    rw [List.length_append,List.length_append,sideBlocks_length,sideBlocks_length,L.sum_eq nd lin ha,R.sum_eq nd lin hb]
    simp only [List.length_cons,List.length_nil]
    have eq := anchor_partition_count nd h3 no3 ha hb d
    omega

private theorem good_perm {F G : List Nat} (p : List.Perm F G) : good13 F = good13 G := by
  have covers (U : Nat) : coversPairs13 F U=coversPairs13 G U := by
    unfold coversPairs13
    congr 1
    funext i
    congr 1
    funext j
    rw [p.any_eq]
  unfold good13
  congr 1
  funext z
  dsimp only [goodCenter13]
  rw [p.all_eq,covers,covers]
  congr 1
  congr 1
  funext i
  unfold degree13
  rw [p.countP_eq]

def Rows13Verified : Prop := ∀ a∈stars,testRight13 a=true

theorem rows13_of_all (h : stars.all testRight13=true) : Rows13Verified :=
  fun a ha => List.all_eq_true.mp h a ha

theorem normalized_cell_of_rows (rows : Rows13Verified)
    {l : Star×Star} (hL : l∈leftTails) {B : Group} (hB : B∈rightProfiles)
    (avoid : avoided (left l) B=true) :
    run13 (fixed13 (left l) B) (slotList (left l) B)=true := by
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hB
  have xr := List.all_eq_true.mp (rows a ha) B mem
  have xr' := List.all_eq_true.mp xr l hL
  simpa [testCell13,avoid] using xr'

/-- Exact conditional classifier. Only normalized numeric right-star leaves
    remain to instantiate; actual Fin13 geometry and final orbit decoding
    are handled by this theorem. -/
theorem double_fano_of_rows (rows : Rows13Verified) (F : List (List (Fin 13)))
    (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    (mnd : ∀ i : Fin 13,3≤F.countP (fun e=>decide (i∈e)))
    (no3 : ¬HasThreeMatching F) : ∃ z L R, DecodedFano13 F z L R := by
  have dmin (i : Fin 13) : 3≤localDegree F i := by simpa [localDegree] using mnd i
  obtain ⟨A,ha,B,hb,ab,heavy⟩ := heavy_anchor_exists13 F nd h3 lin no3 dmin
  have a3 := every_edge_three_disjoint_alternatives nd h3 lin ha no3 dmin
  have right2 : 2≤(leftOnly F B A).length := by
    rw [side_len_disjoint_degree nd h3 no3 hb ha (fun x h k=>ab x k h)] at a3
    omega
  obtain ⟨K⟩ := canonical_anchor_frame nd h3 lin no3 ha hb ab heavy
  obtain ⟨L,D,hD,eL⟩ := canonical_A_group K nd h3 lin no3 ha hb ab heavy
  obtain ⟨R,hR⟩ := canonical_B_group K nd h3 lin no3 ha hb ab right2
  have avo := coded_sides_avoided L R nd h3 lin ha
  have cat : run13 (fixed13 L.group R.group) (slotList L.group R.group)=true := by
    rw [eL] at avo ⊢
    exact normalized_cell_of_rows rows hD hR avo
  have out_iff (x : Fin 13) : x∉A ∧ x∉B ↔ ∃ k, K.outletAt k=x :=
    (K.mem_outlet_iff x).symm.trans (K.outlet_iff x)
  obtain ⟨T,tct,tAB,_tAW,_tBW,dec⟩ :=
    mixed_decoder F nd h3 lin A B ha hb ab L.label R.label K.outletAt L.member_iff R.member_iff out_iff
  have ht : ∀ t∈T, (avail L.group R.group t.1 t.2.1).testBit t.2.2.val=true := by
    intro t member
    obtain ⟨e,he,ed⟩ := dec t member
    have hF := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_filter.mp he).1)
    exact mixed_physical_slot L R nd lin no3 ha hb hF _ _ _ ed
  obtain ⟨S,pick,pS⟩ := mixed_as_pick L.group R.group T tAB ht
  have orig := mixed_mask_permutation L R ab T tAB tct dec
  have mid := (List.reverse_perm S).trans (pS.trans orig)
  have glob := all_code_permutation L R nd h3 lin ha hb ab no3 mid
  let φ := coordinate L R
  let G := S.reverse++fixed13 L.group R.group
  have ndG : G.Nodup := glob.nodup (codeMap_nd nd h3 lin φ (coord_surj L R))
  have lG : MaskLinear13 G := by
    intro p hp q hq n
    exact mask_linear lin φ (coord_inj L R ab) p (glob.symm.subset hp) q (glob.symm.subset hq) n
  have nG : NoThreeMask13 G := by
    intro p hp q hq r hr pq pr qr
    exact mask_no_three no3 φ (coord_surj L R) p (glob.symm.subset hp) q (glob.symm.subset hq)
      r (glob.symm.subset hr) pq pr qr
  have dG (i : Nat) (hi : i∈points) : 3≤degree13 G i := by
    let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
    have e : degree13 G i=F.countP (fun e=>decide (φ j∈e)) := by
      unfold degree13
      rw [glob.symm.countP_eq]
      exact code_deg φ F j
    rw [e]
    exact mnd _
  have out := run13_sound pick cat ndG lG nG dG
  have gw : good13 (F.map (codeMask φ))=true := (good_perm glob).trans out
  exact decode_good13 φ (coord_inj L R ab) (coord_surj L R) gw

#print axioms double_fano_of_rows
end OML.ShanR9A0.B50