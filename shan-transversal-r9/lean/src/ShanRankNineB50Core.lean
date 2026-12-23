import ShanRankNineA0Core

namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000

def points : List Nat := List.range 13

def singleton (i : Nat) : Nat := 1 <<< i

def pop13 (r : Nat) : Nat := points.countP (fun i=>r.testBit i)

def degree13 (F : List Nat) (i : Nat) : Nat := F.countP (fun e=>e.testBit i)

/-- A necessary and sufficient one-edge linearity and no-matching-three gate,
    assuming that the old nonempty triples already obey the same properties. -/
def addable13 (e : Nat) (old : List Nat) : Bool :=
  old.all fun p => Nat.ble (pop13 (e&&&p)) 1 &&
    (e&&&p != 0 || old.all (fun q => ((e|||p)&&&q) != 0))

def sideBlocks (A : Group) (offset : Nat) : List Nat :=
  (List.finRange 3).flatMap fun i => (getStar A i).map (fun p => singleton (offset+i.val) ||| (p<<<6))

def fixed13 (A B : Group) : List Nat := [7,56] ++ sideBlocks A 0 ++ sideBlocks B 3

def mixedMask (i j : Fin 3) (w : Fin 7) : Nat :=
  singleton i.val ||| singleton (3+j.val) ||| singleton (6+w.val)

def slotList (A B : Group) : List (List Nat) :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j =>
    let a := avail A B i j
    ((List.finRange 7).filter (fun w => a.testBit w.val)).map (mixedMask i j)

def enough13 (F : List Nat) (slots : List (List Nat)) : Bool :=
  points.all fun i => Nat.ble 3 (degree13 F i + slots.countP (fun S=>S.any (fun e=>e.testBit i)))

def contains13 (e U : Nat) : Bool := e&&&U == e

def coversPairs13 (F : List Nat) (U : Nat) : Bool :=
  points.all fun i => points.all fun j => i==j || !(U.testBit i && U.testBit j) ||
    F.any (fun e=>e.testBit i && e.testBit j)

/-- Try the checked left seven-set (three anchor labels and its four
    normalized outlet supporters). Its complement plus the center is the
    other candidate. No branch may succeed without verifying actual pairs
    and degrees, and choosing the center remains fully exhaustive. -/
def goodCenter13 (F : List Nat) (z : Nat) : Bool :=
  let A := 967
  let B := (8191 ^^^ A) ||| singleton z
  A.testBit z && F.all (fun e=> contains13 e A || contains13 e B) &&
    coversPairs13 F A && coversPairs13 F B &&
    points.all (fun i=>degree13 F i == (if i=z then 6 else 3))

def good13 (F : List Nat) : Bool := points.any (goodCenter13 F)

def run13 (F : List Nat) (todo : List (List Nat)) : Bool :=
  if enough13 F todo then
    match todo with
    | [] => good13 F
    | t::ts => run13 F ts &&
        t.all (fun e => !addable13 e F || run13 (e::F) ts)
  else true

def testCell13 (B : Group) (ab : Star × Star) : Bool :=
  let A := left ab
  !avoided A B || run13 (fixed13 A B) (slotList A B)

def rightOf13 (a : Star) : List Group := rightOf a

def testLeft13 (a : Star) (ab : Star × Star) : Bool :=
  (rightOf13 a).all (fun B=>testCell13 B ab)

def testRight13 (a : Star) : Bool :=
  (rightOf13 a).all (fun B=>leftTails.all (testCell13 B))

-- One closed numeric row does not yet establish the structural theorem.
theorem checked_empty_right13 : testRight13 [] = true := by decide

#print axioms checked_empty_right13
theorem from_left13 (a : Star) (h : leftTails.all (testLeft13 a)=true) :
    testRight13 a=true := by
  apply List.all_eq_true.mpr
  intro B hB
  apply List.all_eq_true.mpr
  intro C hC
  exact List.all_eq_true.mp (List.all_eq_true.mp h C hC) B hB

end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

/-- At most one selected triple per slot; witness order is slot order. -/
inductive Pick13 : List (List Nat) → List Nat → Prop
  | nil : Pick13 [] []
  | skip {s ss T} : Pick13 ss T → Pick13 (s::ss) T
  | take {s ss e T} : e∈s → Pick13 ss T → Pick13 (s::ss) (e::T)

theorem pick13_count_cap {todo T} (h : Pick13 todo T) (i : Nat) :
    degree13 T i ≤ todo.countP (fun S => S.any (fun e=>e.testBit i)) := by
  induction h with
  | nil => exact Nat.le_refl _
  | @skip s ss T h ih =>
    change _ ≤ List.countP _ (s::ss)
    rw [List.countP_cons]
    split <;> omega
  | @take s ss e T he h ih =>
    unfold degree13 at *
    rw [List.countP_cons,List.countP_cons]
    by_cases p : e.testBit i=true
    · have q : s.any (fun e=>e.testBit i)=true := List.any_eq_true.mpr ⟨e,he,p⟩
      simp [p,q,ih,Nat.succ_le_succ]
    · have c : e.testBit i=false := by cases he' : e.testBit i <;> simp_all
      simp only [c,Bool.false_eq_true,ite_false]
      split <;> omega

def MaskLinear13 (T : List Nat) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p≠q → pop13 (p&&&q) ≤ 1

def NoThreeMask13 (T : List Nat) : Prop :=
  ∀ x∈T, ∀ y∈T, ∀ z∈T, (x&&&y=0) → (x&&&z=0) → (y&&&z=0) → False

theorem addable13_of_global {F : List Nat} {e : Nat}
    (lin : MaskLinear13 F) (no : NoThreeMask13 F) (he : e∈F)
    {old : List Nat} (sub : old⊆F) (distinct : e∉old) : addable13 e old=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have q := Nat.ble_eq_true_of_le (lin e he p (sub hp) (fun eq =>distinct (eq.symm ▸ hp)))
  rw [Bool.and_eq_true]
  refine ⟨q,?_⟩
  by_cases eq : e&&&p=0
  · simp only [eq,bne_self_eq_false,Bool.false_or]
    apply List.all_eq_true.mpr
    intro z hz
    have H : (e|||p)&&&z ≠ 0 := by
      intro cf
      rw [Nat.and_or_distrib_right] at cf
      obtain ⟨a,b⟩ := Nat.or_eq_zero_iff.mp cf
      exact no e he p (sub hp) z (sub hz) eq a b
    simpa using H
  · have H : (e&&&p != 0)=true := by simpa using eq
    simp [H]

theorem run13_sound {todo T F} (sel : Pick13 todo T)
    (ok : run13 F todo = true) (nd : (T.reverse++F).Nodup)
    (lin : MaskLinear13 (T.reverse++F)) (no : NoThreeMask13 (T.reverse++F))
    (deg : ∀ i∈points,3≤degree13 (T.reverse++F) i) :
    good13 (T.reverse++F) = true := by
  induction sel generalizing F with
  | nil =>
    change good13 F = true
    have en : enough13 F [] = true := by
      apply List.all_eq_true.mpr
      intro i hi
      simpa [Nat.ble_eq] using deg i hi
    simpa [run13,en] using ok
  | @skip s ss T h ih =>
    have en : enough13 F (s::ss)=true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hh := deg i hi
      unfold degree13 at hh
      rw [List.countP_append,List.countP_reverse] at hh
      have ub := pick13_count_cap (.skip (s:=s) h) i
      apply Nat.ble_eq_true_of_le
      unfold degree13 at ub ⊢
      omega
    change (if enough13 F (s::ss) then _ else true)=true at ok
    simp [en] at ok
    exact ih ok.1 nd lin no deg
  | @take s ss e T he h ih =>
    have en : enough13 F (s::ss)=true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hh := deg i hi
      unfold degree13 at hh
      rw [List.countP_append,List.countP_reverse] at hh
      have ub := pick13_count_cap (.take he h) i
      apply Nat.ble_eq_true_of_le
      unfold degree13 at ub ⊢
      omega
    change (if enough13 F (s::ss) then _ else true)=true at ok
    simp only [en,ite_true,Bool.and_eq_true] at ok
    have eq : ((e::T).reverse++F)=T.reverse++e::F := by simp
    rw [eq] at nd lin no deg ⊢
    have em : e∈T.reverse++e::F := List.mem_append.mpr (.inr (by simp))
    have ef : e∉F := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    have fs : F⊆T.reverse++e::F := fun {_} hp => List.mem_append.mpr (.inr (by simp [hp]))
    have ad := addable13_of_global lin no em fs ef
    have branch := List.all_eq_true.mp ok.2 e he
    simp [ad] at branch
    exact ih branch nd lin no deg

#print axioms pick13_count_cap
#print axioms addable13_of_global
#print axioms run13_sound
end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

private theorem local_subset_length {α : Type} [BEq α] [LawfulBEq α]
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

private theorem local_nodup_map {α β : Type} (L : List α) (f : α → β) (nd : L.Nodup)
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


theorem singleton_bit (v i : Nat) : (singleton v).testBit i=true ↔ i=v := by
  unfold singleton
  rw [Nat.shiftLeft_eq]
  simp [Nat.testBit_two_pow,eq_comm]

def maskFold (φ : Fin 13→Fin 13) (e : List (Fin 13)) (I : List (Fin 13)) : Nat :=
  I.foldr (fun i acc => if φ i∈e then singleton i.val ||| acc else acc) 0

def codeMask (φ : Fin 13→Fin 13) (e : List (Fin 13)) : Nat :=
  maskFold φ e (List.finRange 13)

theorem fold_bit_iff (φ : Fin 13→Fin 13) (e : List (Fin 13))
    (I : List (Fin 13)) (i : Nat) :
    (maskFold φ e I).testBit i=true ↔ ∃ r∈I, r.val=i ∧ φ r∈e := by
  induction I with
  | nil => simp [maskFold]
  | cons a as ih =>
    change (if φ a∈e then singleton a.val ||| maskFold φ e as else maskFold φ e as).testBit i=true ↔ _
    by_cases h : φ a∈e
    · rw [ite_eq_left h,Nat.testBit_or,Bool.or_eq_true,singleton_bit,ih]
      constructor
      · rintro (q|⟨r,hr,hv,hφ⟩)
        · exact ⟨a,by simp,q.symm,h⟩
        · exact ⟨r,by simp [hr],hv,hφ⟩
      · rintro ⟨r,hr,hv,hφ⟩
        rcases List.mem_cons.mp hr with rfl|hr
        · exact .inl hv.symm
        · exact .inr ⟨r,hr,hv,hφ⟩
    · rw [ite_eq_right h,ih]
      exact ⟨fun ⟨r,hr,hv,hφ⟩ => ⟨r,by simp [hr],hv,hφ⟩, fun ⟨r,hr,hv,hφ⟩ => by
        rcases List.mem_cons.mp hr with rfl|hr
        · exact False.elim (h hφ)
        · exact ⟨r,hr,hv,hφ⟩⟩

theorem code_bit_iff (φ : Fin 13→Fin 13) (e : List (Fin 13)) (i : Fin 13) :
    (codeMask φ e).testBit i.val=true ↔ φ i∈e := by
  rw [codeMask,fold_bit_iff]
  exact ⟨fun ⟨r,_,h,q⟩ => (Fin.ext h : r=i) ▸ q,fun h=>⟨i,List.mem_finRange _,rfl,h⟩⟩

theorem code_high_zero (φ : Fin 13→Fin 13) (e : List (Fin 13)) {i : Nat} (h : 13≤i) :
    (codeMask φ e).testBit i=false := by
  cases p : (codeMask φ e).testBit i
  · rfl
  · obtain ⟨r,_,q,_⟩ := (fold_bit_iff φ e _ i).mp p
    have b := r.isLt
    omega

theorem code_deg (φ : Fin 13→Fin 13) (F : List (List (Fin 13))) (i : Fin 13) :
    degree13 (F.map (codeMask φ)) i.val =
      F.countP (fun e=>decide (φ i∈e)) := by
  unfold degree13
  rw [List.countP_map]
  apply List.countP_congr
  intro e _
  simpa [Function.comp_def] using code_bit_iff φ e i

theorem codeMap_nd {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    (φ : Fin 13→Fin 13) (surj : ∀ y,∃ i,φ i=y) :
    (F.map (codeMask φ)).Nodup := by
  apply local_nodup_map F (codeMask φ) nd
  intro e he f hf eq
  apply Classical.byContradiction
  intro hn
  have inc (x : Fin 13) (hx : x∈e) : x∈f := by
    obtain ⟨i,hi⟩ := surj x
    have q := (code_bit_iff φ e i).mpr (hi.symm ▸ hx)
    rw [eq] at q
    exact hi ▸ (code_bit_iff φ f i).mp q
  have ne : e ≠ [] := by
    intro p
    have h := (h3 e he).1
    simp [p] at h
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil e ne
  have ne2 : e.erase x ≠ [] := by
    intro p
    have l := List.length_erase_of_mem hx
    rw [(h3 e he).1,p] at l
    simp at l
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne2
  obtain ⟨hn2,hy⟩ := (h3 e he).2.mem_erase_iff.mp hy
  exact hn2 (lin e he f hf hn y x hy (inc y hy) hx (inc x hx))

theorem mask_no_three {F : List (List (Fin 13))} (absent : ¬HasThreeMatching F)
    (φ : Fin 13→Fin 13) (surj : ∀ y,∃ i,φ i=y) :
    NoThreeMask13 (F.map (codeMask φ)) := by
  intro p hp q hq r hr pq pr qr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have d (e f : List (Fin 13)) (ec : codeMask φ e &&& codeMask φ f=0) : Disjoint e f := by
    intro x xe xf
    obtain ⟨i,hi⟩ := surj x
    have eB := (code_bit_iff φ e i).mpr (hi.symm ▸ xe)
    have fB := (code_bit_iff φ f i).mpr (hi.symm ▸ xf)
    have z := congrArg (fun r : Nat=>r.testBit i.val) ec
    rw [Nat.testBit_and,eB,fB] at z
    simp at z
  exact absent ⟨a,ha,b,hb,c,hc,d a b pq,d a c pr,d b c qr⟩

theorem mask_linear {F : List (List (Fin 13))} (lin : Linear F)
    (φ : Fin 13→Fin 13) (inj : ∀ i j,φ i=φ j→i=j) :
    MaskLinear13 (F.map (codeMask φ)) := by
  intro p hp q hq dne
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  have diff : e≠f := fun h=>dne (congrArg (codeMask φ) h)
  let S := points.filter (fun i=>(codeMask φ e &&& codeMask φ f).testBit i)
  have sm {i : Nat} (h : i∈S) : ∃ j : Fin 13,j.val=i ∧ φ j∈e ∧ φ j∈f := by
    obtain ⟨b,bb⟩ := List.mem_filter.mp h
    have hi : i<13 := List.mem_range.mp b
    rw [Nat.testBit_and,Bool.and_eq_true] at bb
    let j : Fin 13 := ⟨i,hi⟩
    exact ⟨j,rfl,(code_bit_iff φ e j).mp bb.1,(code_bit_iff φ f j).mp bb.2⟩
  have uniq (a : Nat) (ha : a∈S) (b : Nat) (hb : b∈S) : a=b := by
    obtain ⟨i,hi,ia,ib⟩ := sm ha
    obtain ⟨j,hj,ja,jb⟩ := sm hb
    have same := inj i j (lin e he f hf diff (φ i) (φ j) ia ib ja jb)
    exact hi.symm.trans ((congrArg Fin.val same).trans hj)
  have ndS : S.Nodup := (List.nodup_range).filter _
  cases h : S with
  | nil =>
    unfold pop13
    rw [List.countP_eq_length_filter]
    change S.length≤1
    simp [h]
  | cons a as =>
    have sub : S⊆[a] := fun b hb=>List.mem_singleton.mpr (uniq b hb a (by simp [h]))
    unfold pop13
    rw [List.countP_eq_length_filter]
    exact local_subset_length ndS sub

#print axioms codeMap_nd
#print axioms mask_no_three
#print axioms mask_linear
end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 6500000
set_option maxRecDepth 28000

structure DecodedFano13 (F : List (List (Fin 13))) (z : Fin 13) (L R : List (Fin 13)) : Prop where
  partition_nodup : (z::L++R).Nodup
  left_size : L.length=6
  right_size : R.length=6
  side : ∀ s∈F, s ⊆ z::L ∨ s ⊆ z::R
  pair_left : ∀ a∈z::L, ∀ b∈z::L, a≠b → ∃ s∈F,a∈s ∧ b∈s
  pair_right : ∀ a∈z::R, ∀ b∈z::R, a≠b → ∃ s∈F,a∈s ∧ b∈s
  noncentral_degree : ∀ a∈L++R,F.countP (fun s=>decide (a∈s))=3
  central_degree : F.countP (fun s=>decide (z∈s))=6

private theorem bit_sub {m U i : Nat} (h : contains13 m U=true) (b : m.testBit i=true) :
    U.testBit i=true := by
  have e : m&&&U=m := by simpa [contains13] using h
  have x := congrArg (fun q : Nat=>q.testBit i) e
  simpa [Nat.testBit_and,b] using x

private theorem right_bit (z i : Fin 13) :
    (((8191 ^^^ 967) ||| singleton z.val).testBit i.val=true) ↔
      i=z ∨ (967:Nat).testBit i.val=false := by
  have mask : ∀ r : Fin 13,(8191:Nat).testBit r.val=true := by decide
  rw [Nat.testBit_or,Nat.testBit_xor,mask,Bool.or_eq_true,singleton_bit]
  have h : (i.val=z.val) ↔ i=z := ⟨Fin.ext, fun eq=>congrArg Fin.val eq⟩
  rw [h,or_comm]
  cases s : (967:Nat).testBit i.val <;> simp

private theorem extract_cover_pair {φ : Fin 13→Fin 13} {F : List (List (Fin 13))} {U : Nat}
    (h : coversPairs13 (F.map (codeMask φ)) U=true)
    {i j : Fin 13} (ne : i≠j) (hi : U.testBit i.val=true) (hj : U.testBit j.val=true) :
    ∃ e∈F,φ i∈e ∧ φ j∈e := by
  have m : ∀ d : Fin 13,d.val∈points := fun d=>List.mem_range.mpr d.isLt
  have all := List.all_eq_true.mp (List.all_eq_true.mp h i.val (m i)) j.val (m j)
  have nn : i.val≠j.val := fun e=>ne (Fin.ext e)
  have b : (i.val == j.val)=false := by simpa using nn
  rw [hi,hj,b] at all
  simp only [Bool.and_self, Bool.not_true, Bool.or_self, Bool.false_or] at all
  obtain ⟨mask,hm,p⟩ := List.any_eq_true.mp all
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  rw [Bool.and_eq_true] at p
  exact ⟨e,he,(code_bit_iff φ e i).mp p.1,(code_bit_iff φ e j).mp p.2⟩

theorem decode_good13 {F : List (List (Fin 13))} (φ : Fin 13→Fin 13)
    (inj : ∀ i j,φ i=φ j→i=j) (surj : ∀ x,∃ i,φ i=x)
    (good : good13 (F.map (codeMask φ))=true) : ∃ z L R, DecodedFano13 F z L R := by
  obtain ⟨zz,hzz,hh⟩ := List.any_eq_true.mp good
  let z : Fin 13 := ⟨zz,List.mem_range.mp hzz⟩
  simp only [goodCenter13,Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨az,edges⟩,left⟩,right⟩,degs⟩ := hh
  let A := (List.finRange 13).filter (fun a=>(967:Nat).testBit a.val)
  let R := (List.finRange 13).filter (fun a=> !(967:Nat).testBit a.val)
  let L := A.erase z
  have inA (i : Fin 13) : i∈A ↔ (967:Nat).testBit i.val=true :=
    ⟨fun h=>(List.mem_filter.mp h).2,fun h=>List.mem_filter.mpr ⟨List.mem_finRange _,h⟩⟩
  have inR (i : Fin 13) : i∈R ↔ (967:Nat).testBit i.val=false := by
    simp [R]
  have za : z∈A := (inA _).mpr az
  have p : List.Perm A (z::L) := List.perm_cons_erase za
  have aL (i : Fin 13) : i∈z::L ↔ (967:Nat).testBit i.val=true := p.mem_iff.symm.trans (inA i)
  have bR (i : Fin 13) : i∈z::R ↔ ((8191 ^^^ 967) ||| singleton z.val).testBit i.val=true := by
    rw [List.mem_cons,inR,right_bit]
  have nd : (z::L++R).Nodup := by
    have ndA : A.Nodup := (List.nodup_finRange _).filter _
    have ndR : R.Nodup := (List.nodup_finRange _).filter _
    change ((z::L)++R).Nodup
    apply List.nodup_append.mpr
    refine ⟨p.nodup ndA,ndR,?_⟩
    intro a ha b hb e
    subst b
    have yes := (aL _).mp ha
    have no := (inR _).mp hb
    rw [no] at yes
    contradiction
  have lenA : A.length=7 := by decide
  have lenR : R.length=6 := by decide
  have lenL : L.length=6 := by
    have h := List.length_erase_of_mem za
    rw [lenA] at h
    exact h
  have index_map_in (S : List (Fin 13)) (i : Fin 13) :
      φ i∈S.map φ ↔ i∈S :=
    ⟨fun h=>by obtain ⟨j,hj,e⟩ := List.mem_map.mp h; exact inj j i e ▸ hj,
     fun h=>List.mem_map.mpr ⟨i,h,rfl⟩⟩
  refine ⟨φ z,L.map φ,R.map φ,?_⟩
  refine ⟨?_,by simpa using lenL,by simpa using lenR,?_,?_,?_,?_,?_⟩
  · have hn := local_nodup_map (z::L++R) φ nd (fun i _ j _ e=>inj i j e)
    simpa only [List.map_cons,List.map_append] using hn
  · intro e he
    have ep := List.all_eq_true.mp edges (codeMask φ e) (List.mem_map.mpr ⟨e,he,rfl⟩)
    rw [Bool.or_eq_true] at ep
    rcases ep with h|h
    · left
      intro x hx
      obtain ⟨i,hi⟩ := surj x
      subst x
      have hb := bit_sub h ((code_bit_iff φ e i).mpr hx)
      exact (index_map_in (z::L) i).mpr ((aL i).mpr hb)
    · right
      intro x hx
      obtain ⟨i,hi⟩ := surj x
      subst x
      have hb := bit_sub h ((code_bit_iff φ e i).mpr hx)
      exact (index_map_in (z::R) i).mpr ((bR i).mpr hb)
  · intro a ha b hb hne
    obtain ⟨i,hi⟩ := surj a
    obtain ⟨j,hj⟩ := surj b
    subst a
    subst b
    exact extract_cover_pair left (fun e=>hne (congrArg φ e))
      ((aL i).mp ((index_map_in (z::L) i).mp ha)) ((aL j).mp ((index_map_in (z::L) j).mp hb))
  · intro a ha b hb hne
    obtain ⟨i,hi⟩ := surj a
    obtain ⟨j,hj⟩ := surj b
    subst a
    subst b
    exact extract_cover_pair right (fun e=>hne (congrArg φ e))
      ((bR i).mp ((index_map_in (z::R) i).mp ha)) ((bR j).mp ((index_map_in (z::R) j).mp hb))
  · intro a ha
    obtain ⟨i,hi⟩ := surj a
    subst a
    have hx : φ i∈(L++R).map φ := by simpa only [List.map_append] using ha
    have mem : i∈L++R := (index_map_in (L++R) i).mp hx
    have ne : i.val≠zz := fun c=>(List.nodup_cons.mp nd).1 ((Fin.ext c : i=z) ▸ mem)
    have dd := List.all_eq_true.mp degs i.val (List.mem_range.mpr i.isLt)
    rw [ite_eq_right ne,beq_iff_eq,code_deg] at dd
    exact dd
  · have dd := List.all_eq_true.mp degs zz hzz
    simp only [beq_iff_eq] at dd
    exact (code_deg φ F z).symm.trans dd

#print axioms decode_good13
end OML.ShanR9A0.B50
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

def toL (i : Fin 3) : Fin 13 := ⟨i.val,by have h:=i.isLt; omega⟩
def toR (i : Fin 3) : Fin 13 := ⟨3+i.val,by have h:=i.isLt; omega⟩
def toW (i : Fin 7) : Fin 13 := ⟨6+i.val,by have h:=i.isLt; omega⟩

theorem coordinate_cases (i : Fin 13) : (∃ a : Fin 3,i=toL a) ∨ (∃ b : Fin 3,i=toR b) ∨ (∃ w : Fin 7,i=toW w) := by
  by_cases a : i.val<3
  · exact .inl ⟨⟨i.val,a⟩,rfl⟩
  · by_cases b : i.val<6
    · refine .inr (.inl ⟨⟨i.val-3,by omega⟩,?_⟩)
      apply Fin.ext
      change i.val=3+(i.val-3)
      omega
    · have hi := i.isLt
      refine .inr (.inr ⟨⟨i.val-6,by omega⟩,?_⟩)
      apply Fin.ext
      change i.val=6+(i.val-6)
      omega

def coordinate {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (i : Fin 13) : Fin 13 :=
  if h : i.val<3 then L.label ⟨i.val,h⟩ else
  if h' : i.val<6 then R.label ⟨i.val-3,by omega⟩ else
    K.outletAt ⟨i.val-6,by have hi:=i.isLt; omega⟩

theorem coordL {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (i : Fin 3) : coordinate L R (toL i)=L.label i := by
  simp [coordinate,toL,i.isLt]

theorem coordR {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (i : Fin 3) : coordinate L R (toR i)=R.label i := by
  have h : ¬3+i.val<3 := by omega
  have h' : 3+i.val<6 := by have hi:=i.isLt; omega
  simp [coordinate,toR,h,h']

theorem coordW {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (i : Fin 7) : coordinate L R (toW i)=K.outletAt i := by
  have h : ¬6+i.val<3 := by omega
  have h' : ¬6+i.val<6 := by omega
  simp [coordinate,toW,h,h']

theorem coord_out {F A B} (K : AnchorFrame F A B) (i : Fin 7) :
    K.outletAt i∉A ∧ K.outletAt i∉B :=
  (K.mem_outlet_iff _).mp ((K.outlet_iff _).mpr ⟨i,rfl⟩)

theorem coord_inj {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A) (d : Disjoint A B) :
    ∀ i j,coordinate L R i=coordinate L R j→i=j := by
  intro i j e
  have la (a : Fin 3) : L.label a∈A := (L.member_iff _).mpr ⟨a,rfl⟩
  have rb (b : Fin 3) : R.label b∈B := (R.member_iff _).mpr ⟨b,rfl⟩
  rcases coordinate_cases i with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  all_goals rcases coordinate_cases j with ⟨b,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩
  all_goals simp only [coordL,coordR,coordW] at e
  · exact congrArg toL (L.injective a b e)
  · exact False.elim (d _ (la a) (e.symm ▸ rb b))
  · exact False.elim ((coord_out K b).1 (e ▸ la a))
  · exact False.elim (d _ (la b) (e ▸ rb a))
  · exact congrArg toR (R.injective a b e)
  · exact False.elim ((coord_out K b).2 (e ▸ rb a))
  · exact False.elim ((coord_out K a).1 (e.symm ▸ la b))
  · exact False.elim ((coord_out K a).2 (e.symm ▸ rb b))
  · exact congrArg toW (K.outlet_inj a b e)

theorem coord_surj {F A B K} (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (x : Fin 13) : ∃ i,coordinate L R i=x := by
  by_cases a:x∈A
  · obtain ⟨i,hi⟩ := (L.member_iff _).mp a
    exact ⟨toL i,(coordL L R i).trans hi⟩
  · by_cases b:x∈B
    · obtain ⟨i,hi⟩ := (R.member_iff _).mp b
      exact ⟨toR i,(coordR L R i).trans hi⟩
    · obtain ⟨i,hi⟩ := (K.outlet_iff x).mp ((K.mem_outlet_iff x).mpr ⟨a,b⟩)
      exact ⟨toW i,(coordW L R i).trans hi⟩

#print axioms coord_inj
#print axioms coord_surj
end OML.ShanR9A0.B50