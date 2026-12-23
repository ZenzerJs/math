import ShanDenseFanoCut

namespace ShanDenseSearch

def quickKey (s : Slot) : Nat := s.2.length + if s.1 then 0 else 20

def insertQuick (s : Slot) : List Slot → List Slot
  | [] => [s]
  | t::L => if quickKey s ≤ quickKey t then s::t::L else t::insertQuick s L

def quickSlots : List Slot → List Slot
  | [] => []
  | a::A => insertQuick a (quickSlots A)

theorem insertQuick_perm (s : Slot) (L : List Slot) : (insertQuick s L).Perm (s::L) := by
  induction L with
  | nil => exact .rfl
  | cons t L ih =>
      by_cases h : quickKey s ≤ quickKey t
      · simp [insertQuick,h]
      · simp only [insertQuick,h,ite_false]
        exact (ih.cons t).trans (List.Perm.swap s t L)

theorem quickSlots_perm (L : List Slot) : (quickSlots L).Perm L := by
  induction L with
  | nil => exact .rfl
  | cons a A ih =>
      exact (insertQuick_perm a (quickSlots A)).trans (ih.cons _)

theorem fits_cons_cases {a : Slot} {L : List Slot} {Z : List (Bool × Mask)} (h : Fits (a::L) Z) :
    Fits L Z ∨ ∃ t ∈ a.2, ∃ T, Fits L T ∧ Z = (a.1,t)::T := by
  cases h with
  | skip _ h => exact .inl h
  | take _ _ t hm ht => exact .inr ⟨t,hm,_,ht,rfl⟩

theorem fits_permutation_slots {L K : List Slot} (p : L.Perm K) {Z : List (Bool × Mask)}
    (h : Fits L Z) : ∃ Y, Fits K Y ∧ Y.Perm Z := by
  induction p generalizing Z with
  | nil => exact ⟨Z,h,.rfl⟩
  | cons a p ih =>
      rcases fits_cons_cases h with hS | ⟨t,ht,T,hT,rfl⟩
      · obtain ⟨Y,hY,hP⟩ := ih hS
        exact ⟨Y,.skip _ hY,hP⟩
      · obtain ⟨Y,hY,hP⟩ := ih hT
        cases a
        exact ⟨_,.take _ _ _ ht hY,hP.cons _⟩
  | swap a b L =>
      rcases a with ⟨ka,oa⟩
      rcases b with ⟨kb,ob⟩
      rcases fits_cons_cases h with hS | ⟨tb,htb,T,hT,rfl⟩
      · rcases fits_cons_cases hS with hS' | ⟨ta,hta,T,hT,rfl⟩
        · exact ⟨_,.skip _ (.skip _ hS'),.rfl⟩
        · exact ⟨_,.take _ _ _ hta (.skip _ hT),.rfl⟩
      · rcases fits_cons_cases hT with hS | ⟨ta,hta,U,hU,rfl⟩
        · exact ⟨_,.skip _ (.take _ _ _ htb hS),.rfl⟩
        · exact ⟨_,.take _ _ _ hta (.take _ _ _ htb hU),List.Perm.swap (kb,tb) (ka,ta) U⟩
  | trans p q ih₁ ih₂ =>
      obtain ⟨O,hO,h₁⟩ := ih₁ h
      obtain ⟨P,hP,h₂⟩ := ih₂ hO
      exact ⟨P,hP,h₂.trans h₁⟩

def quickSearch (cap : Nat) : Nat → List Mask → List Slot → Nat → Nat → Bool
  | _, old, _, 0, 0 => minDegree old
  | 0, _, _, _, _ => false
  | fuel+1, old, L, nf, na =>
    match quickSlots L with
    | [] => false
    | (k,opts)::more =>
      enough old ((k,opts)::more) nf na &&
      (((if k then nf else na) > 0 && opts.any (fun t =>
        quickSearch cap fuel (t::old) (trim cap old t more)
          (if k then nf-1 else nf) (if k then na else na-1))) ||
        quickSearch cap fuel old more nf na)

def quickRun (cap : Nat) (old : List Mask) (L : List Slot) (nf na : Nat) : Bool :=
  let live := L.map (fun (k,o) => (k,o.filter (admissible cap old)))
  quickSearch cap live.length old live nf na

theorem quickSearch_pos {cap fuel nf na : Nat} {old : List Mask}
    {L : List Slot} {k : Bool} {o : List Mask} {more : List Slot}
    (hp : 0<nf+na) (hs : quickSlots L = (k,o)::more) :
    quickSearch cap (fuel+1) old L nf na =
      (enough old ((k,o)::more) nf na &&
      (((if k then nf else na) > 0 && o.any (fun t =>
        quickSearch cap fuel (t::old) (trim cap old t more)
          (if k then nf-1 else nf) (if k then na else na-1))) ||
        quickSearch cap fuel old more nf na)) := by
  cases nf <;> cases na <;> simp_all [quickSearch]

theorem quickSearch_complete {cap H} (coh : Coherent cap H) (fuel : Nat)
    (old : List Mask) (L : List Slot) (Z : List (Bool × Mask))
    (hfuel : L.length ≤ fuel) (hfit : Fits L Z)
    (hM : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H)
    (hN : (old ++ Z.map Prod.snd).Nodup)
    (hD : minDegree (old ++ Z.map Prod.snd) = true) :
    quickSearch cap fuel old L (pCount Z true (fun _ => true))
      (pCount Z false (fun _ => true)) = true := by
  induction fuel generalizing old L Z with
  | zero =>
    have hz : L = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    subst L
    cases hfit
    simpa [pCount,quickSearch] using hD
  | succ fuel ih =>
    obtain ⟨Y,hY,hP⟩ := fits_permutation_slots (quickSlots_perm L).symm hfit
    have hYP := (hP.map Prod.snd).append_left old
    have hYM : ∀ e ∈ old ++ Y.map Prod.snd, e ∈ H := fun e he => hM e (hYP.mem_iff.mp he)
    have hYN := hYP.nodup_iff.mpr hN
    have hYD : minDegree (old ++ Y.map Prod.snd) = true := by rwa [minDegree_perm hYP]
    have hL' : (quickSlots L).length ≤ fuel+1 := by rwa [(quickSlots_perm L).length_eq]
    have hc (k : Bool) : pCount Y k (fun _ => true) = pCount Z k (fun _ => true) :=
      hP.countP_eq _
    rw [← hc true,← hc false]
    generalize hQ : quickSlots L = Q at hY hL'
    have he := enough_of_fits hY old hYD
    cases hY with
    | nil => simpa [pCount,quickSearch] using hYD
    | skip a hh =>
      rcases a with ⟨k,o⟩
      have htail : _ ≤ fuel := Nat.le_of_succ_le_succ hL'
      have next := ih old _ _ htail hh hYM hYN hYD
      cases hcF : pCount Y true (fun _ => true) <;> cases hcA : pCount Y false (fun _ => true)
      · have h0 := picks_zero hcF hcA
        subst Y
        simpa [quickSearch] using hYD
      all_goals
        simp [hcF,hcA] at next he
        rw [quickSearch_pos (by omega) hQ]
        simp [he,next]
    | take k o t ht hh =>
      rename_i T P
      have htail : T.length ≤ fuel := Nat.le_of_succ_le_succ hL'
      have hr := rotate_head old t (P.map Prod.snd)
      have hM' : ∀ e ∈ (t::old) ++ P.map Prod.snd, e ∈ H :=
        fun e h => hYM e (hr.mem_iff.mpr h)
      have hN' := hr.nodup hYN
      have hD' : minDegree ((t::old) ++ P.map Prod.snd) = true := by
        rwa [← minDegree_perm hr]
      have hfit' := rem_trim hh coh hM' hN'
      have htail' : (trim cap old t T).length ≤ fuel := by simpa [trim] using htail
      have next := ih _ _ _ htail' hfit' hM' hN' hD'
      cases k
      · simp [pCount_append_picked] at he ⊢
        rw [quickSearch_pos (by omega) hQ,he]
        have hBest : o.any (fun q =>
            quickSearch cap fuel (q::old) (trim cap old q T)
              (pCount P true (fun _ => true)) (pCount P false (fun _ => true))) = true :=
          List.any_eq_true.mpr ⟨t,ht,next⟩
        simp [hBest]
      · simp [pCount_append_picked] at he ⊢
        rw [quickSearch_pos (by omega) hQ,he]
        have hBest : o.any (fun q =>
            quickSearch cap fuel (q::old) (trim cap old q T)
              (pCount P true (fun _ => true)) (pCount P false (fun _ => true))) = true :=
          List.any_eq_true.mpr ⟨t,ht,next⟩
        simp [hBest]

theorem quickRun_of_fits {cap H old L Z} (coh : Coherent cap H) (hfit : Fits L Z)
    (hM : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H)
    (hN : (old ++ Z.map Prod.snd).Nodup)
    (hD : minDegree (old ++ Z.map Prod.snd) = true) :
    quickRun cap old L (pCount Z true (fun _ => true)) (pCount Z false (fun _ => true)) = true := by
  unfold quickRun
  have hfit' := hfit.filters (admissible cap old) (fun z hz =>
    extension_admissible_of_full coh hM hN (List.mem_map.mpr ⟨z,hz,rfl⟩))
  exact quickSearch_complete coh _ _ _ _ (Nat.le_refl _) hfit' hM hN hD

#print axioms quickRun_of_fits
end ShanDenseSearch


namespace ShanDenseSearch

def newTriples (old : List Mask) (t : Mask) : List Mask :=
  old.flatMap (fun u => if disjoint t u then
    (old.filter (fun v => decide (u < v) && disjoint t v && disjoint u v)).map (fun v => (t ||| u) ||| v)
    else [])

def triplesUnion : List Mask → List Mask
  | [] => []
  | t::ts => newTriples ts t ++ triplesUnion ts

def noDisjointUnion (U : List Mask) (t : Mask) : Bool :=
  U.all (fun u => !disjoint t u)

def turboTrim (old : List Mask) (t : Mask) (L : List Slot) : List Slot :=
  let U := newTriples old t
  L.map (fun (k,o) => (k,o.filter (fun q => linearPair t q && noDisjointUnion U q)))

def turboInitialSlots (old : List Mask) (L : List Slot) : List Slot :=
  let U := triplesUnion old
  L.map (fun (k,o) => (k,o.filter (fun q => old.all (linearPair q) && noDisjointUnion U q)))

theorem adm_forbids_disjoint_triple {cap : Nat} {old : List Mask} {q t u v : Mask}
    (ha : admissible cap old q = true) (ht : t ∈ old) (hu : u ∈ old) (hv : v ∈ old)
    (hqt : disjoint q t = true) (hqu : disjoint q u = true) (hqv : disjoint q v = true)
    (htu : disjoint t u = true) (htv : disjoint t v = true) (huv : disjoint u v = true) :
    False := by
  let d := old.filter (disjoint q)
  let e := d.filter (disjoint t)
  have htD : t ∈ d := List.mem_filter.mpr ⟨ht,hqt⟩
  have huE : u ∈ e := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu,hqu⟩,htu⟩
  have hvE : v ∈ e := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hv,hqv⟩,htv⟩
  have ht' := (Bool.and_eq_true_iff.mp ha).2
  have hcut := List.all_eq_true.mp ht' t htD
  have hu' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcut).2 u huE
  have hv' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hu').2 v hvE
  exact Bool.not_eq.mp hv' huv

theorem newTriples_mem {old : List Mask} {t x : Mask} (h : x ∈ newTriples old t) :
    ∃ u ∈ old, ∃ v ∈ old, disjoint t u = true ∧ disjoint t v = true ∧ disjoint u v = true ∧ x=(t|||u)|||v := by
  obtain ⟨u,hu,hx⟩ := List.mem_flatMap.mp h
  by_cases htu : disjoint t u = true
  · rw [ite_eq_left htu] at hx
    obtain ⟨v,hv,hEq⟩ := List.mem_map.mp hx
    obtain ⟨hv,hvv⟩ := List.mem_filter.mp hv
    have htv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hvv).1).2
    have huv := (Bool.and_eq_true_iff.mp hvv).2
    exact ⟨u,hu,v,hv,htu,htv,huv,hEq.symm⟩
  · rw [ite_eq_right htu] at hx
    exact False.elim (List.not_mem_nil hx)

theorem triplesUnion_mem {old : List Mask} {x : Mask} (h : x ∈ triplesUnion old) :
    ∃ t ∈ old, ∃ u ∈ old, ∃ v ∈ old,
      disjoint t u = true ∧ disjoint t v = true ∧ disjoint u v = true ∧ x=(t|||u)|||v := by
  induction old with
  | nil => simp [triplesUnion] at h
  | cons t old ih =>
      dsimp [triplesUnion] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨u,hu,v,hv,htU,htV,hUV,he⟩ := newTriples_mem h
        exact ⟨t,List.mem_cons_self,u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,htU,htV,hUV,he⟩
      · obtain ⟨a,ha,u,hu,v,hv,htU,htV,hUV,he⟩ := ih h
        exact ⟨a,List.mem_cons_of_mem _ ha,u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,htU,htV,hUV,he⟩

theorem union_disj_right (q t u : Mask) : disjoint q (t|||u) = (disjoint q t && disjoint q u) := by
  unfold disjoint
  rw [Nat.and_or_distrib_left]
  exact Bool.eq_iff_iff.mpr (by rw [Bool.and_eq_true]; simp [Nat.or_eq_zero_iff])

theorem adm_noDisjointUnion {cap : Nat} {old : List Mask} {q : Mask} (ha : admissible cap old q = true) :
    noDisjointUnion (triplesUnion old) q = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨t,ht,u,hu,v,hv,htu,htv,huv,rfl⟩ := triplesUnion_mem hx
  apply Bool.not_eq.mpr
  intro h
  have hD₁ := (Bool.and_eq_true_iff.mp (show ((disjoint q (t|||u)) && disjoint q v)=true by
    rwa [← union_disj_right])).1
  have hqv := (Bool.and_eq_true_iff.mp (show ((disjoint q (t|||u)) && disjoint q v)=true by
    rwa [← union_disj_right])).2
  rw [union_disj_right] at hD₁
  exact adm_forbids_disjoint_triple ha ht hu hv
    (Bool.and_eq_true_iff.mp hD₁).1 (Bool.and_eq_true_iff.mp hD₁).2 hqv htu htv huv

theorem turbo_trim_of_full {cap H old L Z t}
    (f : Fits L Z) (h : Coherent cap H)
    (hM : ∀ e ∈ (t :: old) ++ Z.map Prod.snd, e ∈ H)
    (hN : ((t :: old) ++ Z.map Prod.snd).Nodup) :
    Fits (turboTrim old t L) Z := by
  apply f.filters
  intro z hz
  have hzt : z.2 ∈ Z.map Prod.snd := List.mem_map.mpr ⟨z,hz,rfl⟩
  have ha := extension_admissible_of_full h hM hN hzt
  have hlin := (Bool.and_eq_true_iff.mp ha).1
  have h' := List.all_eq_true.mp hlin t (by simp)
  refine Bool.and_eq_true_iff.mpr ⟨by simpa [linear_symm] using h',?_⟩
  unfold noDisjointUnion
  apply List.all_eq_true.mpr
  intro x hx
  apply Bool.not_eq.mpr
  intro hd
  obtain ⟨u,hu,v,hv,htu,htv,huv,rfl⟩ := newTriples_mem hx
  rw [union_disj_right,union_disj_right] at hd
  have ha' := Bool.and_eq_true_iff.mp hd
  have hb' := Bool.and_eq_true_iff.mp ha'.1
  exact adm_forbids_disjoint_triple ha (by simp) (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv)
    hb'.1 hb'.2 ha'.2 htu htv huv

theorem turbo_initial_of_full {cap H old L Z} (coh : Coherent cap H) (hfit : Fits L Z)
    (hM : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H) (hN : (old ++ Z.map Prod.snd).Nodup) :
    Fits (turboInitialSlots old L) Z := by
  apply hfit.filters
  intro z hz
  have ha := extension_admissible_of_full coh hM hN (List.mem_map.mpr ⟨z,hz,rfl⟩)
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ha).1,adm_noDisjointUnion ha⟩

#print axioms turbo_initial_of_full
#print axioms turbo_trim_of_full
end ShanDenseSearch


namespace ShanDenseSearch
def turboSearch (cap : Nat) : Nat → List Mask → List Slot → Nat → Nat → Bool
  | _, old, _, 0, 0 => minDegree old
  | 0, _, _, _, _ => false
  | fuel+1, old, L, nf, na =>
    match quickSlots L with
    | [] => false
    | (k,opts)::more =>
      enough old ((k,opts)::more) nf na &&
      (((if k then nf else na) > 0 && opts.any (fun t =>
        turboSearch cap fuel (t::old) (turboTrim old t more)
          (if k then nf-1 else nf) (if k then na else na-1))) ||
        turboSearch cap fuel old more nf na)

def turboRun (cap : Nat) (old : List Mask) (L : List Slot) (nf na : Nat) : Bool :=
  let live := turboInitialSlots old L
  turboSearch cap live.length old live nf na

theorem turboSearch_pos {cap fuel nf na : Nat} {old : List Mask}
    {L : List Slot} {k : Bool} {o : List Mask} {more : List Slot}
    (hp : 0<nf+na) (hs : quickSlots L = (k,o)::more) :
    turboSearch cap (fuel+1) old L nf na =
      (enough old ((k,o)::more) nf na &&
      (((if k then nf else na) > 0 && o.any (fun t =>
        turboSearch cap fuel (t::old) (turboTrim old t more)
          (if k then nf-1 else nf) (if k then na else na-1))) ||
        turboSearch cap fuel old more nf na)) := by
  cases nf <;> cases na <;> simp_all [turboSearch]

theorem turboSearch_complete {cap H} (coh : Coherent cap H) (fuel : Nat)
    (old : List Mask) (L : List Slot) (Z : List (Bool × Mask))
    (hfuel : L.length ≤ fuel) (hfit : Fits L Z)
    (hM : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H)
    (hN : (old ++ Z.map Prod.snd).Nodup)
    (hD : minDegree (old ++ Z.map Prod.snd) = true) :
    turboSearch cap fuel old L (pCount Z true (fun _ => true))
      (pCount Z false (fun _ => true)) = true := by
  induction fuel generalizing old L Z with
  | zero =>
    have hz : L = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    subst L
    cases hfit
    simpa [pCount,turboSearch] using hD
  | succ fuel ih =>
    obtain ⟨Y,hY,hP⟩ := fits_permutation_slots (quickSlots_perm L).symm hfit
    have hYP := (hP.map Prod.snd).append_left old
    have hYM : ∀ e ∈ old ++ Y.map Prod.snd, e ∈ H := fun e he => hM e (hYP.mem_iff.mp he)
    have hYN := hYP.nodup_iff.mpr hN
    have hYD : minDegree (old ++ Y.map Prod.snd) = true := by rwa [minDegree_perm hYP]
    have hL' : (quickSlots L).length ≤ fuel+1 := by rwa [(quickSlots_perm L).length_eq]
    have hc (k : Bool) : pCount Y k (fun _ => true) = pCount Z k (fun _ => true) :=
      hP.countP_eq _
    rw [← hc true,← hc false]
    generalize hQ : quickSlots L = Q at hY hL'
    have he := enough_of_fits hY old hYD
    cases hY with
    | nil => simpa [pCount,turboSearch] using hYD
    | skip a hh =>
      rcases a with ⟨k,o⟩
      have htail : _ ≤ fuel := Nat.le_of_succ_le_succ hL'
      have next := ih old _ _ htail hh hYM hYN hYD
      cases hcF : pCount Y true (fun _ => true) <;> cases hcA : pCount Y false (fun _ => true)
      · have h0 := picks_zero hcF hcA
        subst Y
        simpa [turboSearch] using hYD
      all_goals
        simp [hcF,hcA] at next he
        rw [turboSearch_pos (by omega) hQ]
        simp [he,next]
    | take k o t ht hh =>
      rename_i T P
      have htail : T.length ≤ fuel := Nat.le_of_succ_le_succ hL'
      have hr := rotate_head old t (P.map Prod.snd)
      have hM' : ∀ e ∈ (t::old) ++ P.map Prod.snd, e ∈ H :=
        fun e h => hYM e (hr.mem_iff.mpr h)
      have hN' := hr.nodup hYN
      have hD' : minDegree ((t::old) ++ P.map Prod.snd) = true := by
        rwa [← minDegree_perm hr]
      have hfit' := turbo_trim_of_full hh coh hM' hN'
      have htail' : (turboTrim old t T).length ≤ fuel := by simpa [turboTrim] using htail
      have next := ih _ _ _ htail' hfit' hM' hN' hD'
      cases k
      · simp [pCount_append_picked] at he ⊢
        rw [turboSearch_pos (by omega) hQ,he]
        have hBest : o.any (fun q =>
            turboSearch cap fuel (q::old) (turboTrim old q T)
              (pCount P true (fun _ => true)) (pCount P false (fun _ => true))) = true :=
          List.any_eq_true.mpr ⟨t,ht,next⟩
        simp [hBest]
      · simp [pCount_append_picked] at he ⊢
        rw [turboSearch_pos (by omega) hQ,he]
        have hBest : o.any (fun q =>
            turboSearch cap fuel (q::old) (turboTrim old q T)
              (pCount P true (fun _ => true)) (pCount P false (fun _ => true))) = true :=
          List.any_eq_true.mpr ⟨t,ht,next⟩
        simp [hBest]

theorem turboRun_of_fits {cap H old L Z} (coh : Coherent cap H) (hfit : Fits L Z)
    (hM : ∀ e ∈ old ++ Z.map Prod.snd, e ∈ H)
    (hN : (old ++ Z.map Prod.snd).Nodup)
    (hD : minDegree (old ++ Z.map Prod.snd) = true) :
    turboRun cap old L (pCount Z true (fun _ => true)) (pCount Z false (fun _ => true)) = true := by
  unfold turboRun
  have hfit' := turbo_initial_of_full coh hfit hM hN
  exact turboSearch_complete coh _ _ _ _ (Nat.le_refl _) hfit' hM hN hD


#print axioms turboRun_of_fits
end ShanDenseSearch


namespace ShanDenseSearch

def turboEval (cap : Nat) (s : CutState) : Bool :=
  turboSearch cap s.fuel s.old s.slots s.nf s.na

def turboStep (_cap : Nat) (s : CutState) : Sum Bool (List CutState) :=
  if s.nf+s.na == 0 then .inl (minDegree s.old)
  else
    match s.fuel, quickSlots s.slots with
    | f+1, (k,o)::more =>
      if enough s.old ((k,o)::more) s.nf s.na then
        let acts := if (if k then s.nf else s.na) == 0 then [] else
          o.map fun t =>
            { fuel := f, old := t::s.old, slots := turboTrim s.old t more,
              nf := if k then s.nf-1 else s.nf, na := if k then s.na else s.na-1 }
        .inr (acts ++ [{ s with fuel:=f,slots:=more }])
      else .inl false
    | _,_ => .inl false

def turboStepEval (cap : Nat) : Sum Bool (List CutState) → Bool
  | .inl b => b
  | .inr S => S.any (turboEval cap)

theorem turboStep_correct (cap : Nat) (s : CutState) :
    turboStepEval cap (turboStep cap s) = turboEval cap s := by
  rcases s with ⟨fuel,old,L,nf,na⟩
  by_cases hz : nf+na=0
  · have hf : nf=0 := by omega
    have ha : na=0 := by omega
    simp [turboStep,turboStepEval,turboEval,hf,ha,turboSearch]
  · have hpos : 0<nf+na := by omega
    cases fuel with
    | zero => cases nf <;> cases na <;> simp_all [turboStep,turboStepEval,turboEval,turboSearch]
    | succ fuel =>
      cases hL : quickSlots L with
      | nil => cases nf <;> cases na <;> simp_all [turboStep,turboStepEval,turboEval,turboSearch]
      | cons a more =>
        rcases a with ⟨k,o⟩
        simp only [turboStep,turboEval,beq_iff_eq,hz,ite_false,hL]
        rw [turboSearch_pos hpos hL]
        by_cases he : enough old ((k,o)::more) nf na = true
        · by_cases hh : (if k then nf else na)=0
          · simp [he,hh,turboStepEval,turboEval]
          · have hp : (if k then nf else na)>0 := by omega
            simp [he,hh,hp,turboStepEval,turboEval,Function.comp_def]
        · have hff := Bool.eq_false_iff.mpr he
          simp [hff,turboStepEval]

def turboFrontier (cap : Nat) : Nat → CutState → List CutState
  | 0,s => [s]
  | n+1,s =>
    match turboStep cap s with
    | .inl true => [s]
    | .inl false => []
    | .inr S => S.flatMap (turboFrontier cap n)

theorem turboFrontier_correct (cap depth : Nat) (s : CutState) :
    (turboFrontier cap depth s).any (turboEval cap) = turboEval cap s := by
  induction depth generalizing s with
  | zero => simp [turboFrontier]
  | succ n ih =>
    cases hs : turboStep cap s with
    | inl b => cases b <;> simp [turboFrontier,hs,← turboStep_correct cap s,turboStepEval]
    | inr L =>
      simp only [turboFrontier,hs,List.any_flatMap,ih]
      rw [← turboStep_correct cap s,hs,turboStepEval]

def turboInitial (_cap : Nat) (old : List Mask) (L : List Slot) (nf na : Nat) : CutState :=
  let stock := turboInitialSlots old L
  {fuel:=stock.length,old:=old,slots:=stock,nf:=nf,na:=na}

theorem turboInitial_eval (cap : Nat) (old : List Mask) (L : List Slot) (nf na : Nat) :
    turboEval cap (turboInitial cap old L nf na) = turboRun cap old L nf na := rfl

def turboLeaves (cap depth : Nat) (old : List Mask) (L : List Slot) (nf na : Nat) : List CutState :=
  turboFrontier cap depth (turboInitial cap old L nf na)

theorem turboLeaves_eval (cap depth : Nat) (old : List Mask) (L : List Slot) (nf na : Nat) :
    (turboLeaves cap depth old L nf na).any (turboEval cap) = turboRun cap old L nf na := by
  rw [turboLeaves,turboFrontier_correct,turboInitial_eval]

def turboAt (s : Nat) (L : List CutState) (j : Nat) : Bool :=
  match L[j]? with
  | none => false
  | some q => turboEval s q

theorem turboAny_false {s : Nat} {L : List CutState} (h : ∀ j < L.length, turboAt s L j = false) :
    L.any (turboEval s) = false := by
  apply List.any_eq_false.mpr
  intro a ha hEq
  obtain ⟨j,hj,hr⟩ := List.mem_iff_getElem.mp ha
  have hp := h j hj
  unfold turboAt at hp
  have hGet : L[j]? = some a := List.getElem?_eq_some_iff.mpr ⟨hj,hr⟩
  rw [hGet] at hp
  simp [hEq] at hp

#print axioms turboFrontier_correct
#print axioms turboLeaves_eval
end ShanDenseSearch


namespace ShanDenseSearch
def sixSeed (u : Nat) : List Mask := aSeed u ++ [3200,12416,5376,10496,9728,6656]
def sixParts (u w : Nat) : List (List Slot) :=
  splitF (slotFamily (sixSeed u) (List.range 7) ((List.range 7).map (· + 7))) w
def turboSixPartFront (m u w i d : Nat) : List CutState :=
  match (sixParts u w)[i]? with
  | none => []
  | some L => turboLeaves 6 d (sixSeed u) L w (m-6-u-w)
def turboSixFast (m u w : Nat) : Bool :=
  seedOK 6 (sixSeed u) &&
    (sixParts u w).any (fun L => turboRun 6 (sixSeed u) L w (m-6-u-w))
theorem turboSixFast_of_parts {m u w d : Nat}
    (h : ∀ i < (sixParts u w).length, (turboSixPartFront m u w i d).any (turboEval 6) = false) :
    turboSixFast m u w = false := by
  unfold turboSixFast
  suffices h' : (sixParts u w).any (fun L => turboRun 6 (sixSeed u) L w (m-6-u-w)) = false by
    rw [h',Bool.and_false]
  apply List.any_eq_false.mpr
  intro L hL hTrue
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hL
  have hh := h i hi
  have hGet : (sixParts u w)[i]? = some L := List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
  unfold turboSixPartFront at hh
  rw [hGet,turboLeaves_eval,hTrue] at hh
  contradiction
#print axioms turboSixFast_of_parts
end ShanDenseSearch
