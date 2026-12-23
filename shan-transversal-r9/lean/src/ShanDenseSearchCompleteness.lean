import ShanDenseSemantics

namespace ShanDenseSearch

inductive Fits : List Slot → List (Bool × Mask) → Prop
  | nil : Fits [] []
  | skip (a) : Fits L Z → Fits (a :: L) Z
  | take (k) (opts) (t) : t ∈ opts → Fits L Z →
      Fits ((k, opts) :: L) ((k, t) :: Z)

def pCount (Z : List (Bool × Mask)) (k : Bool) (g : Mask → Bool) : Nat :=
  Z.countP (fun z => z.1 == k && g z.2)

def sCount (L : List Slot) (k : Bool) (g : Mask → Bool) : Nat :=
  L.countP (fun z => z.1 == k && z.2.any g)

theorem fits_count {L Z} (h : Fits L Z) (k : Bool) (g : Mask → Bool) :
    pCount Z k g ≤ sCount L k g := by
  induction h with
  | nil => simp [pCount, sCount]
  | skip a h ih =>
    simp only [sCount, List.countP_cons] at *
    split <;> omega
  | take j opts t ht h ih =>
    simp only [pCount, sCount, List.countP_cons] at *
    by_cases x : (j == k && g t) = true
    · have hg : g t = true := (Bool.and_eq_true_iff.mp x).2
      have hk : (j == k) = true := (Bool.and_eq_true_iff.mp x).1
      have ho : opts.any g = true := List.any_eq_true.mpr ⟨t, ht, hg⟩
      simp [hg, hk, ho] at *
      omega
    · simp [x]
      split <;> omega

theorem lor_fold_bit (out : Mask) (L : List Mask) (i : Nat) :
   (L.foldl (· ||| ·) out).testBit i = (out.testBit i || L.any (fun t => t.testBit i)) := by
  induction L generalizing out with
  | nil => simp
  | cons t ts ih => simp [ih, Nat.testBit_or, Bool.or_assoc]

theorem union_bit (a : Slot) (i : Nat) :
    (slotUnion a).testBit i = a.2.any (fun t => t.testBit i) := by
  simp [slotUnion, lor_fold_bit]

theorem degree_live (L : List Slot) (k : Bool) (i : Nat) :
    degree ((live L k).map slotUnion) i = sCount L k (fun t => t.testBit i) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk ab opts =>
      cases opts with
      | nil => simpa [live, degree, sCount] using ih
      | cons t ts =>
        by_cases h : (ab == k) = true
        · simp [live, degree, sCount, List.filter_cons, h, union_bit, List.countP_eq_length_filter] at *
          split <;> simp [ih]
        · simpa [live, degree, sCount, List.filter_cons, h, union_bit, List.countP_eq_length_filter] using ih

end ShanDenseSearch

namespace ShanDenseSearch

theorem any_const_true (x : List Mask) : x.any (fun _ => true) = !x.isEmpty := by
  cases x <;> rfl

theorem live_length (L : List Slot) (k : Bool) :
    (live L k).length = sCount L k (fun _ => true) := by
  simp [live, sCount, List.countP_eq_length_filter, any_const_true]

theorem pCount_bound (Z : List (Bool × Mask)) (k : Bool) (g : Mask → Bool) :
    pCount Z k g ≤ pCount Z k (fun _ => true) := by
  induction Z with
  | nil => simp [pCount]
  | cons a as ih =>
    simp only [pCount, List.countP_cons, Bool.and_true] at *
    by_cases hk : (a.1 == k) = true
    · simp [hk]
      split <;> omega
    · simpa [hk] using ih

theorem picked_degree (Z : List (Bool × Mask)) (i : Nat) :
    degree (Z.map Prod.snd) i =
      pCount Z false (fun t => t.testBit i) + pCount Z true (fun t => t.testBit i) := by
  induction Z with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk k t =>
      cases k <;> cases hb : t.testBit i <;>
        simp [degree, pCount, List.countP_eq_length_filter, hb] at * <;> omega

theorem degree_append (A B : List Mask) (i : Nat) :
    degree (A ++ B) i = degree A i + degree B i := by
  simp [degree]

theorem enough_of_fits {L Z} (h : Fits L Z) (old : List Mask)
    (hm : minDegree (old ++ Z.map Prod.snd) = true) :
    enough old L (pCount Z true (fun _ => true)) (pCount Z false (fun _ => true)) = true := by
  have hf := fits_count h true (fun _ => true)
  have ha := fits_count h false (fun _ => true)
  rw [← live_length] at hf ha
  unfold enough
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
  refine ⟨⟨hf, ha⟩, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hi' := List.all_eq_true.mp hm _ hi
  rw [decide_eq_true_eq, degree_append, picked_degree] at hi'
  rw [decide_eq_true_eq, degree_live, degree_live]
  have htf := Nat.le_min.mpr ⟨pCount_bound Z true (fun t => t.testBit i), fits_count h true (fun t => t.testBit i)⟩
  have hta := Nat.le_min.mpr ⟨pCount_bound Z false (fun t => t.testBit i), fits_count h false (fun t => t.testBit i)⟩
  omega

end ShanDenseSearch

namespace ShanDenseSearch

theorem Fits.filters {L Z} (h : Fits L Z) (f : Mask → Bool)
    (hf : ∀ z ∈ Z, f z.2 = true) :
    Fits (L.map (fun (k,o) => (k,o.filter f))) Z := by
  induction h with
  | nil => exact .nil
  | skip a _ ih => exact .skip _ (ih hf)
  | take k opts t ht h ih =>
    exact .take k _ t (List.mem_filter.mpr ⟨ht, hf (k,t) List.mem_cons_self⟩)
      (ih (fun z hz => hf z (by simp [hz])))

theorem linear_symm (a b : Mask) : linearPair a b = linearPair b a := by
  unfold linearPair
  rw [Nat.and_comm a b]

def Coherent (cap : Nat) (H : List Mask) : Prop :=
  ∀ (old : List Mask) (t : Mask), (t :: old).Nodup →
    (∀ e ∈ t :: old, e ∈ H) → admissible cap old t = true

theorem extension_admissible_of_full {cap H old rest t}
    (h : Coherent cap H) (hM : ∀ e ∈ old ++ rest, e ∈ H)
    (hN : (old ++ rest).Nodup) (ht : t ∈ rest) :
    admissible cap old t = true := by
  apply h
  · rw [List.nodup_cons]
    obtain ⟨hA, _, hsep⟩ := List.nodup_append.mp hN
    exact ⟨fun ha => hsep _ ha _ ht rfl, hA⟩
  · intro e he
    rcases List.mem_cons.mp he with h | h
    · subst e
      exact hM _ (List.mem_append_right _ ht)
    · exact hM _ (List.mem_append_left _ h)

theorem rem_trim {cap H old L Z t}
    (f : Fits L Z) (h : Coherent cap H)
    (hM : ∀ e ∈ (t :: old) ++ Z.map Prod.snd, e ∈ H)
    (hN : ((t :: old) ++ Z.map Prod.snd).Nodup) :
    Fits (trim cap old t L) Z := by
  apply f.filters
  intro z hz
  have hzt : z.2 ∈ Z.map Prod.snd := List.mem_map.mpr ⟨z, hz, rfl⟩
  have had := extension_admissible_of_full h hM hN hzt
  have hlin := (Bool.and_eq_true_iff.mp had).1
  have need := List.all_eq_true.mp hlin t (by simp)
  simp [had, linear_symm t z.2, need]

theorem minDegree_perm {A B : List Mask} (h : A.Perm B) :
    minDegree A = minDegree B := by
  have d (i : Nat) : degree A i = degree B i := by
    simpa [degree, List.countP_eq_length_filter] using
      h.countP_eq (fun t => t.testBit i)
  simp [minDegree, d]

theorem rotate_head (old : List Mask) (t : Mask) (more : List Mask) :
    (old ++ t :: more).Perm ((t :: old) ++ more) := by
  have p : (old ++ [t]).Perm ([t] ++ old) := List.perm_append_comm
  have pp := p.append_right more
  simpa only [List.append_assoc, List.singleton_append] using pp

theorem picks_zero {Z : List (Bool × Mask)}
    (f : pCount Z true (fun _ => true) = 0)
    (a : pCount Z false (fun _ => true) = 0) : Z = [] := by
  cases Z with
  | nil => rfl
  | cons x xs =>
    cases x with
    | mk k t =>
      cases k <;> simp [pCount] at *

end ShanDenseSearch

namespace ShanDenseSearch

theorem pCount_append_picked (Z : List (Bool × Mask)) (k j : Bool) (t : Mask) :
    pCount ((j,t)::Z) k (fun _ => true) =
      if j == k then pCount Z k (fun _ => true) + 1 else pCount Z k (fun _ => true) := by
  cases k <;> cases j <;> simp [pCount]

theorem search_cons_of_pos {cap fuel nf na : Nat} {old : List Mask}
    {kind : Bool} {opts : List Mask} {more : List Slot} (h : 0 < nf + na) :
    search cap (fuel+1) old ((kind,opts)::more) nf na =
      (enough old ((kind, opts) :: more) nf na &&
      (let nf' := if kind then nf - 1 else nf
       let na' := if kind then na else na - 1
       (((if kind then nf else na) > 0) &&
         opts.any (fun t => admissible cap old t &&
           search cap fuel (t :: old) (trim cap old t more) nf' na'))
       || search cap fuel old more nf na)) := by
  cases nf <;> cases na <;> simp_all [search]

theorem search_of_fits {cap H} (coh : Coherent cap H) (fuel : Nat)
    (old : List Mask) (L : List Slot) (Z : List (Bool × Mask))
    (hfuel : L.length ≤ fuel) (hfit : Fits L Z)
    (hM : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H)
    (hN : (old ++ Z.map Prod.snd).Nodup)
    (hD : minDegree (old ++ Z.map Prod.snd) = true) :
    search cap fuel old L (pCount Z true (fun _ => true))
      (pCount Z false (fun _ => true)) = true := by
  induction fuel generalizing old L Z with
  | zero =>
    have hz : L = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    subst L
    cases hfit
    simpa [pCount, search] using hD
  | succ fuel ih =>
    have hE := enough_of_fits hfit old hD
    cases hfit with
    | nil => simpa [pCount, search] using hD
    | skip a hfit =>
      rcases a with ⟨k,o⟩
      have htail : _ ≤ fuel := Nat.le_of_succ_le_succ hfuel
      have next := ih old _ _ htail hfit hM hN hD
      cases hcF : pCount Z true (fun _ => true) <;>
        cases hcA : pCount Z false (fun _ => true)
      · have nZ := picks_zero hcF hcA
        subst Z
        simpa [search] using hD
      all_goals
        simp [hcF,hcA] at next hE
        simp [search,hE,next]
    | take k opts t ht hfit =>
      rename_i L Z
      have htail : L.length ≤ fuel := Nat.le_of_succ_le_succ hfuel
      have htIn : t ∈ ((k,t) :: Z).map Prod.snd := by simp
      have htOK := extension_admissible_of_full coh hM hN htIn
      have hperm := rotate_head old t (Z.map Prod.snd)
      have hM' : ∀ e ∈ (t :: old) ++ Z.map Prod.snd, e ∈ H :=
        fun e he => hM e ((hperm.mem_iff).mpr he)
      have hN' := hperm.nodup hN
      have hD' : minDegree ((t :: old) ++ Z.map Prod.snd) = true := by
        rw [← minDegree_perm hperm]
        exact hD
      have hfit' := rem_trim hfit coh hM' hN'
      have htail' : (trim cap old t L).length ≤ fuel := by simpa [trim] using htail
      have next := ih _ _ _ htail' hfit' hM' hN' hD'
      cases k
      · simp [pCount_append_picked] at hE ⊢
        rw [search_cons_of_pos (by omega), hE]
        have hchosen : opts.any (fun q =>
            admissible cap old q &&
              search cap fuel (q :: old) (trim cap old q L)
                (pCount Z true (fun _ => true)) (pCount Z false (fun _ => true))) = true :=
          List.any_eq_true.mpr ⟨t,ht,Bool.and_eq_true_iff.mpr ⟨htOK,next⟩⟩
        simp [hchosen]
      · simp [pCount_append_picked] at hE ⊢
        rw [search_cons_of_pos (by omega), hE]
        have hchosen : opts.any (fun q =>
            admissible cap old q &&
              search cap fuel (q :: old) (trim cap old q L)
                (pCount Z true (fun _ => true)) (pCount Z false (fun _ => true))) = true :=
          List.any_eq_true.mpr ⟨t,ht,Bool.and_eq_true_iff.mpr ⟨htOK,next⟩⟩
        simp [hchosen]

end ShanDenseSearch

namespace ShanDenseSearch

theorem run_of_fits {cap H old L Z} (coh : Coherent cap H) (hfit : Fits L Z)
    (hM : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H)
    (hN : (old ++ Z.map Prod.snd).Nodup)
    (hD : minDegree (old ++ Z.map Prod.snd) = true) :
    run cap old L (pCount Z true (fun _ => true)) (pCount Z false (fun _ => true)) = true := by
  unfold run
  have hfit' := hfit.filters (admissible cap old) (fun z hz =>
    extension_admissible_of_full coh hM hN (List.mem_map.mpr ⟨z,hz,rfl⟩))
  exact search_of_fits coh _ _ _ _ (Nat.le_refl _) hfit' hM hN hD

theorem seedOK_of_coherent {cap H seed} (coh : Coherent cap H)
    (hM : ∀ e ∈ seed, e ∈ H) (hN : seed.Nodup) : seedOK cap seed = true := by
  induction seed with
  | nil => rfl
  | cons t ts ih =>
      exact Bool.and_eq_true_iff.mpr ⟨coh ts t hN hM,
        ih (fun e he => hM e (List.mem_cons_of_mem _ he)) (List.nodup_cons.mp hN).2⟩

theorem fanoRow_of_fits {m u w : Nat} {H : List Mask} {Z : List (Bool × Mask)}
    (coh : Coherent 4 H)
    (hfit : Fits (slotFamily (aSeed u ++ fanoSeed) (List.range 7)
      ((List.range 7).map (· + 7))) Z)
    (hM : ∀ e ∈ (aSeed u ++ fanoSeed) ++ Z.map Prod.snd, e ∈ H)
    (hN : ((aSeed u ++ fanoSeed) ++ Z.map Prod.snd).Nodup)
    (hD : minDegree ((aSeed u ++ fanoSeed) ++ Z.map Prod.snd) = true)
    (hF : pCount Z true (fun _ => true) = w)
    (hA : pCount Z false (fun _ => true) = m - 4 - u - w) : fanoRow m u w = true := by
  have hSeedM : ∀ e ∈ aSeed u ++ fanoSeed, e ∈ H := fun e he =>
    hM e (List.mem_append_left _ he)
  have hSeedN : (aSeed u ++ fanoSeed).Nodup := (List.nodup_append.mp hN).1
  have hrow := run_of_fits coh hfit hM hN hD
  rw [hF,hA] at hrow
  exact Bool.and_eq_true_iff.mpr ⟨seedOK_of_coherent coh hSeedM hSeedN,hrow⟩

#print axioms enough_of_fits
#print axioms rem_trim
#print axioms search_of_fits
#print axioms run_of_fits
#print axioms fanoRow_of_fits
end ShanDenseSearch

namespace ShanDenseSemantics
theorem coherent_of_semantics {cap : Nat} {H : List Mask}
    (htr : ∀ e ∈ H, triple e) (hlin : Linear H)
    (hnot : ¬HasFour H) (hres : RemainderBound cap H) :
    ShanDenseSearch.Coherent cap H := by
  intro old t hnd hM
  exact admissible_of_embedded_cons (fun e he => hM e he) hnd htr hlin hnot hres

#print axioms coherent_of_semantics
end ShanDenseSemantics

namespace ShanDenseSearch

theorem exists_fits_perm_of_coverage {L : List Slot} {E : List Mask}
    (hN : E.Nodup)
    (hC : ∀ t ∈ E, ∃ s ∈ L, t ∈ s.2)
    (hU : ∀ s ∈ L, ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y) :
    ∃ Z, Fits L Z ∧ (Z.map Prod.snd).Perm E := by
  classical
  induction L generalizing E with
  | nil =>
      have e : E = [] := List.eq_nil_iff_forall_not_mem.mpr (fun t ht => by
        obtain ⟨s, hs, _⟩ := hC t ht
        simp at hs)
      subst E
      exact ⟨[],.nil,List.Perm.nil⟩
  | cons s L ih =>
      rcases s with ⟨k,opts⟩
      by_cases hex : ∃ x ∈ E, x ∈ opts
      · obtain ⟨x,hx,hxo⟩ := hex
        have hhC : ∀ t ∈ E.erase x, ∃ s ∈ L, t ∈ s.2 := by
          intro t ht
          obtain ⟨htx,hte⟩ := hN.mem_erase_iff.mp ht
          obtain ⟨s,hs,hso⟩ := hC t hte
          rcases List.mem_cons.mp hs with h | h
          · subst s
            exact False.elim (htx (hU (k,opts) (by simp) t hte x hx hso hxo))
          · exact ⟨s,h,hso⟩
        have hhU : ∀ s ∈ L, ∀ y ∈ E.erase x, ∀ z ∈ E.erase x, y ∈ s.2 → z ∈ s.2 → y = z :=
          fun s hs y hy z hz hys hzs =>
            hU s (List.mem_cons_of_mem _ hs) y (List.mem_of_mem_erase hy)
              z (List.mem_of_mem_erase hz) hys hzs
        obtain ⟨Z,hf,hp⟩ := ih (hN.erase x) hhC hhU
        exact ⟨(k,x)::Z, Fits.take k opts x hxo hf,
          (hp.cons x).trans (List.perm_cons_erase hx).symm⟩
      · have hhC : ∀ t ∈ E, ∃ s ∈ L, t ∈ s.2 := by
          intro t ht
          obtain ⟨s,hs,hso⟩ := hC t ht
          rcases List.mem_cons.mp hs with h | h
          · subst s
            exact False.elim (hex ⟨t,ht,hso⟩)
          · exact ⟨s,h,hso⟩
        have hhU : ∀ s ∈ L, ∀ y ∈ E, ∀ z ∈ E, y ∈ s.2 → z ∈ s.2 → y = z :=
          fun s hs => hU s (List.mem_cons_of_mem _ hs)
        obtain ⟨Z,hf,hp⟩ := ih hN hhC hhU
        exact ⟨Z,Fits.skip (k,opts) hf,hp⟩

theorem Fits.tag_property {L : List Slot} {Z : List (Bool × Mask)}
    (h : Fits L Z) {P : Bool → Mask → Prop}
    (hP : ∀ s ∈ L, ∀ t ∈ s.2, P s.1 t) :
    ∀ z ∈ Z, P z.1 z.2 := by
  induction h with
  | nil => simp
  | skip _ _ ih =>
      exact ih (fun s hs => hP s (List.mem_cons_of_mem _ hs))
  | take k opts t ht _ ih =>
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · subst z
        exact hP (k,opts) (by simp) t ht
      · exact ih (fun s hs => hP s (List.mem_cons_of_mem _ hs)) z e

theorem Fits.pCount_tag {L : List Slot} {Z : List (Bool × Mask)}
    (h : Fits L Z) (tag : Mask → Bool)
    (hp : ∀ s ∈ L, ∀ t ∈ s.2, s.1 = tag t) (side : Bool) :
    pCount Z side (fun _ => true) = (Z.map Prod.snd).countP (fun t => tag t == side) := by
  have hP := h.tag_property (P := fun k t => k = tag t) hp
  simp only [pCount, Bool.and_true, List.countP_map]
  apply List.countP_congr
  intro ⟨k,t⟩ hz
  have hh := hP (k,t) hz
  change k = tag t at hh
  change (k == side) = true ↔ (tag t == side) = true
  rw [hh]

#print axioms exists_fits_perm_of_coverage
#print axioms Fits.tag_property
#print axioms Fits.pCount_tag

end ShanDenseSearch
