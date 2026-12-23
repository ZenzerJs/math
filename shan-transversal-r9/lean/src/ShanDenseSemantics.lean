import ShanDenseSearch

namespace ShanDenseSemantics

abbrev Mask := Nat
abbrev Label := Fin 14

def bit (a : Mask) (i : Label) : Prop := a.testBit i.val = true
def support (a : Mask) : List Label := (List.finRange 14).filter fun i => a.testBit i.val
def triple (a : Mask) : Prop := a < 2^14 ∧ (support a).length = 3
def disjoint (a b : Mask) : Prop := a &&& b = 0
def disjointB (a b : Mask) : Bool := (a &&& b) == 0
def oneCommon (a b : Mask) : Prop :=
  ∀ i j : Label, bit a i → bit b i → bit a j → bit b j → i = j
def linearPairB (a b : Mask) : Bool :=
  let i := a &&& b
  (i &&& (i - 1)) == 0

theorem mem_support {a : Mask} {i : Label} : i ∈ support a ↔ bit a i := by
  simp [support, bit, List.mem_finRange]

theorem triple_nonzero {a : Mask} (h : triple a) : a ≠ 0 := by
  intro ha
  subst a
  have hn : support 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    simpa [bit] using mem_support.mp hi
  have := h.2
  rw [hn] at this
  contradiction

theorem disjointB_eq_true {a b : Mask} : disjointB a b = true ↔ disjoint a b := by
  exact beq_iff_eq

theorem disjoint_symm {a b : Mask} : disjoint a b → disjoint b a := by
  intro h
  simpa [disjoint, Nat.and_comm] using h

theorem not_disjoint_self {a : Mask} (h : a ≠ 0) : ¬ disjoint a a := by
  simpa [disjoint] using h

theorem disjoint_labels_iff {a b : Mask} (ha : a < 2^14) :
    disjoint a b ↔ ∀ i : Label, ¬ (bit a i ∧ bit b i) := by
  constructor
  · intro h i hi
    have hx : (a &&& b).testBit i.val = true := by
      simp [bit] at hi
      simp [Nat.testBit_and, hi.1, hi.2]
    change a &&& b = 0 at h
    rw [h] at hx
    simp at hx
  · intro h
    unfold disjoint
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 14
    · have hh := h ⟨i, hi⟩
      simp only [bit] at hh
      cases h₁ : a.testBit i <;> cases h₂ : b.testBit i <;> simp_all
    · have hp : a < 2^i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hp]

theorem linearPairB_eq_true {a b : Mask} (ha : a < 2^14) :
    linearPairB a b = true ↔ oneCommon a b := by
  let k := a &&& b
  have hk : k < 2^14 := by
    dsimp [k]
    rw [Nat.and_comm]
    exact Nat.and_lt_two_pow b ha
  change ((k &&& (k-1)) == 0) = true ↔ oneCommon a b
  rw [beq_iff_eq]
  by_cases hz : k = 0
  · rw [hz]
    constructor
    · intro _ i j hai hbi _ _
      have ht : k.testBit i.val = true := by
        simp [k, bit] at hai hbi ⊢
        simp [hai, hbi]
      simp [hz] at ht
    · simp
  rw [Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz]
  constructor
  · rintro ⟨l, hl⟩ i j hai hbi haj hbj
    have hi : k.testBit i.val = true := by
      simp [k, bit] at hai hbi ⊢
      simp [hai, hbi]
    have hj : k.testBit j.val = true := by
      simp [k, bit] at haj hbj ⊢
      simp [haj, hbj]
    rw [hl, Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
    exact Fin.ext (hi.symm.trans hj)
  · intro h
    have hex : ∃ i : Label, k.testBit i.val = true := by
      classical
      by_cases hn : ∃ i : Label, k.testBit i.val = true
      · exact hn
      exfalso
      apply hz
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 14
      · have hno : k.testBit i ≠ true := fun ht => hn ⟨⟨i, hi⟩, ht⟩
        cases hki : k.testBit i <;> simp_all
      · have hpow : k < 2^i := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hpow]
    obtain ⟨i, hi⟩ := hex
    refine ⟨i.val, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases hj : i.val = j
    · simpa [hj] using hi
    · have hzero : k.testBit j = false := by
        by_cases hbelow : j < 14
        · cases hbit : k.testBit j
          · rfl
          · exfalso
            have h₁ : bit a i ∧ bit b i := by simpa [k, bit] using hi
            have h₂ : bit a ⟨j, hbelow⟩ ∧ bit b ⟨j, hbelow⟩ := by simpa [k, bit] using hbit
            exact hj (congrArg Fin.val (h i ⟨j, hbelow⟩ h₁.1 h₁.2 h₂.1 h₂.2))
        · exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hj, hzero]

def HasFour (H : List Mask) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H,
    disjoint a b ∧ disjoint a c ∧ disjoint a d ∧
    disjoint b c ∧ disjoint b d ∧ disjoint c d

def hasFourB (H : List Mask) : Bool :=
  H.any fun a => H.any fun b => H.any fun c => H.any fun d =>
     disjointB a b && (disjointB a c && (disjointB a d &&
     (disjointB b c && (disjointB b d && disjointB c d))))

theorem hasFourB_eq_true (H : List Mask) : hasFourB H = true ↔ HasFour H := by
  simp [hasFourB, HasFour, disjointB_eq_true, Bool.and_eq_true]

theorem hasFour_mono {H K : List Mask} (hs : H ⊆ K) : HasFour H → HasFour K := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, h⟩
  exact ⟨a, hs ha, b, hs hb, c, hs hc, d, hs hd, h⟩

def residue (H : List Mask) (a b : Mask) : List Mask :=
  H.filter fun e => disjointB a e && disjointB b e

theorem mem_residue {H : List Mask} {a b e : Mask} :
    e ∈ residue H a b ↔ e ∈ H ∧ disjoint a e ∧ disjoint b e := by
  simp [residue, Bool.and_eq_true, disjointB_eq_true]

theorem residue_intersecting {H : List Mask} {a b : Mask}
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) (hn : ¬ HasFour H) :
    ∀ c ∈ residue H a b, ∀ d ∈ residue H a b, ¬ disjoint c d := by
  intro c hc d hd hcd
  rcases mem_residue.mp hc with ⟨hc, hac, hbc⟩
  rcases mem_residue.mp hd with ⟨hd, had, hbd⟩
  exact hn ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩

def RemainderBound (cap : Nat) (H : List Mask) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, disjoint a b → (residue H a b).length ≤ cap

theorem remainderBound_sublist {cap : Nat} {H K : List Mask}
    (s : H.Sublist K) (h : RemainderBound cap K) : RemainderBound cap H := by
  intro a ha b hb hab
  exact Nat.le_trans (s.filter _).length_le (h a (s.subset ha) b (s.subset hb) hab)

#print axioms disjoint_labels_iff
#print axioms linearPairB_eq_true
#print axioms hasFourB_eq_true
#print axioms residue_intersecting
#print axioms remainderBound_sublist
end ShanDenseSemantics


namespace ShanDenseSemantics

def Linear (H : List Mask) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a ≠ b → oneCommon a b

def MinDegree (H : List Mask) : Prop :=
  ∀ i : Label, 4 ≤ (H.filter fun t => t.testBit i.val).length

theorem remainderBound_subset {cap : Nat} {H K : List Mask}
    (s : H ⊆ K) (hn : H.Nodup) (h : RemainderBound cap K) : RemainderBound cap H := by
  intro a ha b hb hab
  have hn' : (residue H a b).Nodup := hn.filter _
  have hs : residue H a b ⊆ residue K a b := by
    intro e he
    rcases mem_residue.mp he with ⟨he, h1, h2⟩
    exact mem_residue.mpr ⟨s he, h1, h2⟩
  exact Nat.le_trans (hn'.length_le_of_subset hs) (h a (s ha) b (s hb) hab)

theorem disjointB_or (u v e : Mask) :
    disjointB (u ||| v) e = (disjointB u e && disjointB v e) := by
  apply Bool.eq_iff_iff.mpr
  simp [disjointB, beq_iff_eq, Nat.and_or_distrib_right, Nat.or_eq_zero_iff]

theorem search_minDegree_iff (H : List Mask) :
    ShanDenseSearch.minDegree H = true ↔ MinDegree H := by
  unfold MinDegree
  simp only [ShanDenseSearch.minDegree, ShanDenseSearch.vertices, ShanDenseSearch.degree,
    List.all_eq_true, List.mem_range]
  constructor
  · intro h i
    exact of_decide_eq_true (h i.val i.isLt)
  · intro h i hi
    exact decide_eq_true (h ⟨i,hi⟩)

theorem admissible_of_embedded_cons {cap : Nat} {H old : List Mask} {t : Mask}
    (hsub : t :: old ⊆ H) (hnd : (t :: old).Nodup)
    (htr : ∀ e ∈ H, triple e) (hl : Linear H)
    (hn : ¬ HasFour H) (hr : RemainderBound cap H) :
    ShanDenseSearch.admissible cap old t = true := by
  have hin : t ∈ H := hsub (by simp)
  have hmem : ∀ e ∈ old, e ∈ H := fun e he => hsub (by simp [he])
  have hR := remainderBound_subset hsub hnd hr
  have ht0 : ∀ e ∈ old, t ≠ e := by
    intro e he h
    exact (List.nodup_cons.mp hnd).1 (h ▸ he)
  change
    (old.all (linearPairB t) &&
    (old.filter (disjointB t)).all (fun u =>
      let e := (old.filter (disjointB t)).filter (disjointB u)
      e.length <= cap &&
      e.all (fun v =>
        ((old.filter (disjointB (u ||| v))).length < cap) &&
        e.all (fun w => !(disjointB v w))))) = true
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro e he
    exact (linearPairB_eq_true (ha := (htr t hin).1)).mpr
      (hl t hin e (hmem e he) (ht0 e he))
  · apply List.all_eq_true.mpr
    intro u hu
    rcases List.mem_filter.mp hu with ⟨hu, htu⟩
    have htu' := disjointB_eq_true.mp htu
    let E := (old.filter (disjointB t)).filter (disjointB u)
    have hE : E = residue old t u := by
      simp [E, residue, Bool.and_comm]
    change (decide (E.length ≤ cap) && E.all (fun v =>
      decide ((old.filter (disjointB (u ||| v))).length < cap) &&
      E.all (fun w => !(disjointB v w)))) = true
    rw [Bool.and_eq_true]
    constructor
    · apply decide_eq_true
      rw [hE]
      exact Nat.le_trans ((List.sublist_cons_self t old).filter _).length_le
        (hR t (by simp) u (by simp [hu]) htu')
    · apply List.all_eq_true.mpr
      intro v hv
      have hparts := mem_residue.mp (hE ▸ hv)
      rcases hparts with ⟨hvOld, htv, huv⟩
      rw [Bool.and_eq_true]
      constructor
      · apply decide_eq_true
        have hlen := hR u (by simp [hu]) v (by simp [hvOld]) huv
        have htu'' := disjointB_eq_true.mpr (disjoint_symm htu')
        have htv'' := disjointB_eq_true.mpr (disjoint_symm htv)
        have hres : residue (t :: old) u v = t :: old.filter (disjointB (u ||| v)) := by
          rw [show disjointB (u ||| v) = (fun e => disjointB u e && disjointB v e)
            from funext (disjointB_or u v)]
          simp [residue, htu'', htv'']
        rw [hres] at hlen
        simp only [List.length_cons] at hlen
        omega
      · apply List.all_eq_true.mpr
        intro w hw
        have hparts' := mem_residue.mp (hE ▸ hw)
        rcases hparts' with ⟨hwOld, htw, huw⟩
        cases hh : disjointB v w
        · rfl
        · exfalso
          exact hn ⟨t, hin, u, hmem u hu, v, hmem v hvOld, w, hmem w hwOld,
            htu', htv, htw, huv, huw, disjointB_eq_true.mp hh⟩

#print axioms remainderBound_subset
#print axioms search_minDegree_iff
#print axioms admissible_of_embedded_cons
end ShanDenseSemantics


namespace ShanDenseSemantics

def vertexMask (i : Nat) : Mask := (1 : Nat) <<< i
def pairMask (i j : Nat) : Mask := vertexMask i ||| vertexMask j

theorem bit_vertex (i : Nat) (j : Label) :
    bit (vertexMask i) j ↔ i = j.val := by
  simp [bit, vertexMask, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem bit_or (a b : Mask) (i : Label) :
    bit (a ||| b) i ↔ bit a i ∨ bit b i := by
  simp [bit, Nat.testBit_or, Bool.or_eq_true]

theorem pairMask_lt {i j : Nat} (hi : i < 14) (hj : j < 14) :
    pairMask i j < 2^14 := by
  unfold pairMask vertexMask
  apply Nat.or_lt_two_pow
  · simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (a := 2) (by decide) hi
  · simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (a := 2) (by decide) hj

theorem chooseTwo_pair_mem {xs : List Nat} {i j : Nat}
    (hi : i ∈ xs) (hj : j ∈ xs) (hlt : i < j) :
    pairMask i j ∈ ShanDenseSearch.chooseTwo xs := by
  unfold ShanDenseSearch.chooseTwo
  apply List.mem_flatMap.mpr
  refine ⟨i, hi, List.mem_map.mpr ?_⟩
  exact ⟨j, List.mem_filter.mpr ⟨hj, decide_eq_true hlt⟩, rfl⟩

theorem chooseTwo_pair_of_mem {xs : List Nat} {p : Mask}
    (h : p ∈ ShanDenseSearch.chooseTwo xs) :
    ∃ i ∈ xs, ∃ j ∈ xs, i < j ∧ p = pairMask i j := by
  unfold ShanDenseSearch.chooseTwo at h
  rcases List.mem_flatMap.mp h with ⟨i,hi,h⟩
  rcases List.mem_map.mp h with ⟨j,hj,hp⟩
  rcases List.mem_filter.mp hj with ⟨hj,hlt⟩
  exact ⟨i, hi, j, hj, of_decide_eq_true hlt, hp.symm⟩

theorem linearPairB_of_pair_inside {seed : List Mask} {i j q : Nat}
    (hi : i < 14) (hj : j < 14)
    (hlin : ∀ e ∈ seed, oneCommon (pairMask i j ||| vertexMask q) e) :
    seed.all (linearPairB (pairMask i j)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply (linearPairB_eq_true (pairMask_lt hi hj)).mpr
  intro x y hx hxe hy hye
  exact hlin e he x y ((bit_or _ _ _).mpr (.inl hx)) hxe
    ((bit_or _ _ _).mpr (.inl hy)) hye

theorem slot_F_mem {seed U V : List Mask} {i j q : Nat}
    (hi : i ∈ V) (hj : j ∈ V) (hq : q ∈ U) (hlt : i < j)
    (hi14 : i < 14) (hj14 : j < 14)
    (hlin : ∀ e ∈ seed, oneCommon (pairMask i j ||| vertexMask q) e) :
    ∃ s ∈ ShanDenseSearch.slotFamily seed U V,
      s.1 = true ∧ pairMask i j ||| vertexMask q ∈ s.2 := by
  refine ⟨(true, U.map (fun v => pairMask i j ||| vertexMask v)), ?_, rfl, ?_⟩
  · unfold ShanDenseSearch.slotFamily
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨pairMask i j, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨chooseTwo_pair_mem hi hj hlt,
      linearPairB_of_pair_inside hi14 hj14 hlin⟩
  · exact List.mem_map.mpr ⟨q, hq, rfl⟩

theorem slot_A_mem {seed U V : List Mask} {i j q : Nat}
    (hi : i ∈ U) (hj : j ∈ U) (hq : q ∈ V) (hlt : i < j)
    (hi14 : i < 14) (hj14 : j < 14)
    (hlin : ∀ e ∈ seed, oneCommon (pairMask i j ||| vertexMask q) e) :
    ∃ s ∈ ShanDenseSearch.slotFamily seed U V,
      s.1 = false ∧ pairMask i j ||| vertexMask q ∈ s.2 := by
  refine ⟨(false, V.map (fun v => pairMask i j ||| vertexMask v)), ?_, rfl, ?_⟩
  · unfold ShanDenseSearch.slotFamily
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨pairMask i j, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨chooseTwo_pair_mem hi hj hlt,
      linearPairB_of_pair_inside hi14 hj14 hlin⟩
  · exact List.mem_map.mpr ⟨q, hq, rfl⟩

theorem at_most_one_pair_slot {xs H : List Mask} {i j : Nat}
    (hi : i < 14) (hj : j < 14) (hij : i < j) (hl : Linear H)
    {x y : Mask} (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : x ∈ xs.map (fun v => pairMask i j ||| vertexMask v))
    (hy : y ∈ xs.map (fun v => pairMask i j ||| vertexMask v)) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  exfalso
  rcases List.mem_map.mp hx with ⟨a, _, ha⟩
  rcases List.mem_map.mp hy with ⟨b, _, hb⟩
  let I : Label := ⟨i, hi⟩
  let J : Label := ⟨j, hj⟩
  have hIb : bit (pairMask i j) I := (bit_or _ _ _).mpr (.inl ((bit_vertex _ _).mpr rfl))
  have hJb : bit (pairMask i j) J := (bit_or _ _ _).mpr (.inr ((bit_vertex _ _).mpr rfl))
  have hxI : bit x I := ha ▸ (bit_or _ _ _).mpr (.inl hIb)
  have hxJ : bit x J := ha ▸ (bit_or _ _ _).mpr (.inl hJb)
  have hyI : bit y I := hb ▸ (bit_or _ _ _).mpr (.inl hIb)
  have hyJ : bit y J := hb ▸ (bit_or _ _ _).mpr (.inl hJb)
  have h := congrArg Fin.val (hl x hxH y hyH hxy I J hxI hyI hxJ hyJ)
  change i = j at h
  omega

theorem slot_at_most_one {seed U V H : List Mask} {s : ShanDenseSearch.Slot}
    (hU : ∀ i ∈ U, i < 14) (hV : ∀ i ∈ V, i < 14)
    (hl : Linear H) (hs : s ∈ ShanDenseSearch.slotFamily seed U V)
    {x y : Mask} (hxH : x ∈ H) (hyH : y ∈ H) (hx : x ∈ s.2) (hy : y ∈ s.2) :
    x = y := by
  unfold ShanDenseSearch.slotFamily at hs
  rcases List.mem_append.mp hs with hf | ha
  · rcases List.mem_map.mp hf with ⟨p,hp,rfl⟩
    rcases chooseTwo_pair_of_mem (List.mem_filter.mp hp).1 with ⟨i,hi,j,hj,hlt,rfl⟩
    exact at_most_one_pair_slot (hV i hi) (hV j hj) hlt hl hxH hyH hx hy
  · rcases List.mem_map.mp ha with ⟨p,hp,rfl⟩
    rcases chooseTwo_pair_of_mem (List.mem_filter.mp hp).1 with ⟨i,hi,j,hj,hlt,rfl⟩
    exact at_most_one_pair_slot (hU i hi) (hU j hj) hlt hl hxH hyH hx hy

#print axioms slot_F_mem
#print axioms slot_A_mem
#print axioms slot_at_most_one

end ShanDenseSemantics


namespace ShanDenseSemantics

theorem mask_of_support_three {t : Mask} (ht : triple t) :
    ∃ i j k : Label, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ support t = [i,j,k] ∧
      t = pairMask i.val j.val ||| vertexMask k.val := by
  let s := support t
  have hl : s.length = 3 := ht.2
  let i := s[0]'(by omega)
  let j := s[1]'(by omega)
  let k := s[2]'(by omega)
  have hs : support t = [i,j,k] := List.eq_getElem_of_length_eq_three s hl
  have nd : (support t).Nodup := (List.nodup_finRange 14).filter _
  rw [hs] at nd
  have hne : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    simpa [List.nodup_cons, and_assoc] using nd
  refine ⟨i,j,k,hne.1,hne.2.1,hne.2.2,hs,?_⟩
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 14
  · let y : Label := ⟨x,hx⟩
    apply Bool.eq_iff_iff.mpr
    change bit t y ↔ bit (pairMask i.val j.val ||| vertexMask k.val) y
    rw [← mem_support, hs, bit_or, pairMask, bit_or]
    simp [bit_vertex, Fin.ext_iff, or_assoc, eq_comm]
  · have h1 : t < 2^x := Nat.lt_of_lt_of_le ht.1
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (pairMask i.val j.val ||| vertexMask k.val) < 2^14 := by
      apply Nat.or_lt_two_pow (pairMask_lt i.isLt j.isLt)
      simpa [vertexMask, Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (a := 2) (by decide) k.isLt
    have h3 : (pairMask i.val j.val ||| vertexMask k.val) < 2^x :=
      Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h3]

theorem mixed_slot_coverage {seed U V H : List Mask} {t : Mask}
    (hcover : ∀ i < 14, i ∈ U ∨ i ∈ V)
    (hH : seed ⊆ H) (hlin : Linear H) (htH : t ∈ H)
    (ht : triple t) (hnew : t ∉ seed)
    (hU : (∀ x : Label, bit t x → x.val ∈ U) → t ∈ seed)
    (hV : (∀ x : Label, bit t x → x.val ∈ V) → t ∈ seed) :
    ∃ s ∈ ShanDenseSearch.slotFamily seed U V, t ∈ s.2 := by
  obtain ⟨i,j,k,hij,hik,hjk,hs,he⟩ := mask_of_support_three ht
  have hrel : ∀ b ∈ seed, oneCommon t b :=
    fun b hb => hlin t htH b (hH hb) (fun e => hnew (e.symm ▸ hb))
  have helpU : ∀ x y z : Label, x ≠ y →
      x.val ∈ U → y.val ∈ U → z.val ∈ V →
      t = pairMask x.val y.val ||| vertexMask z.val →
      ∃ s ∈ ShanDenseSearch.slotFamily seed U V, t ∈ s.2 := by
    intro x y z hxy hx hy hz hEq
    have hlxy : x.val ≠ y.val := fun e => hxy (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hlxy with hlt | hlt
    · have hr : ∀ b ∈ seed, oneCommon (pairMask x.val y.val ||| vertexMask z.val) b := by
        simpa [← hEq] using hrel
      obtain ⟨s,hm,_,hs'⟩ := slot_A_mem hx hy hz hlt x.isLt y.isLt hr
      exact ⟨s,hm,hEq.symm ▸ hs'⟩
    · have hEq' : t = pairMask y.val x.val ||| vertexMask z.val := by
        simpa [pairMask, Nat.or_comm] using hEq
      have hr : ∀ b ∈ seed, oneCommon (pairMask y.val x.val ||| vertexMask z.val) b := by
        simpa [← hEq'] using hrel
      obtain ⟨s,hm,_,hs'⟩ := slot_A_mem hy hx hz hlt y.isLt x.isLt hr
      exact ⟨s,hm,hEq'.symm ▸ hs'⟩
  have helpV : ∀ x y z : Label, x ≠ y →
      x.val ∈ V → y.val ∈ V → z.val ∈ U →
      t = pairMask x.val y.val ||| vertexMask z.val →
      ∃ s ∈ ShanDenseSearch.slotFamily seed U V, t ∈ s.2 := by
    intro x y z hxy hx hy hz hEq
    have hlxy : x.val ≠ y.val := fun e => hxy (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hlxy with hlt | hlt
    · have hr : ∀ b ∈ seed, oneCommon (pairMask x.val y.val ||| vertexMask z.val) b := by
        simpa [← hEq] using hrel
      obtain ⟨s,hm,_,hs'⟩ := slot_F_mem hx hy hz hlt x.isLt y.isLt hr
      exact ⟨s,hm,hEq.symm ▸ hs'⟩
    · have hEq' : t = pairMask y.val x.val ||| vertexMask z.val := by
        simpa [pairMask, Nat.or_comm] using hEq
      have hr : ∀ b ∈ seed, oneCommon (pairMask y.val x.val ||| vertexMask z.val) b := by
        simpa [← hEq'] using hrel
      obtain ⟨s,hm,_,hs'⟩ := slot_F_mem hy hx hz hlt y.isLt x.isLt hr
      exact ⟨s,hm,hEq'.symm ▸ hs'⟩
  have he' : t = pairMask i.val k.val ||| vertexMask j.val := by
    rw [he]
    unfold pairMask
    ac_rfl
  have he'' : t = pairMask j.val k.val ||| vertexMask i.val := by
    rw [he]
    unfold pairMask
    ac_rfl
  rcases hcover i.val i.isLt with hi | hi <;>
    rcases hcover j.val j.isLt with hj | hj <;>
    rcases hcover k.val k.isLt with hk | hk
  · exfalso
    apply hnew
    apply hU
    intro x hx
    have hm := mem_support.mpr hx
    rw [hs] at hm
    simpa using (show x = i ∨ x = j ∨ x = k → x.val ∈ U from
      fun h => h.elim (fun h => h.symm ▸ hi) (fun h => h.elim
      (fun h => h.symm ▸ hj) (fun h => h.symm ▸ hk))) (by simpa using hm)
  · exact helpU i j k hij hi hj hk he
  · exact helpU i k j hik hi hk hj he'
  · exact helpV j k i hjk hj hk hi he''
  · exact helpU j k i hjk hj hk hi he''
  · exact helpV i k j hik hi hk hj he'
  · exact helpV i j k hij hi hj hk he
  · exfalso
    apply hnew
    apply hV
    intro x hx
    have hm := mem_support.mpr hx
    rw [hs] at hm
    have hm' : x = i ∨ x = j ∨ x = k := by simpa using hm
    rcases hm' with h | h | h
    · exact h.symm ▸ hi
    · exact h.symm ▸ hj
    · exact h.symm ▸ hk

#print axioms mask_of_support_three
#print axioms mixed_slot_coverage
end ShanDenseSemantics
