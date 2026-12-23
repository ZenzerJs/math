import Fano2424Orbit
namespace ShanDenseSearch.Fano2424.DAG

abbrev Dom := Array (List Mask)
def ed (D : Dom) (i : Nat) : Mask := ((D[i/7]?.getD [])[i%7]?).getD 0
def Full (D : Dom) (H : List Mask) (s : Nat) : Prop := ∀ i, s.testBit i → ed D i ∈ H
def Dead (D : Dom) (H : List Mask) (s : Nat) : Prop := ¬ Full D H s

theorem full_sub {D H s t} (hs : s &&& t = s) (h : Full D H t) : Full D H s := by
  intro i hi
  have q := congrArg (fun n : Nat => n.testBit i) hs
  simp [hi] at q
  exact h i q

theorem full_add {D H s i} (hs : Full D H s) (hi : ed D i ∈ H) : Full D H (s ||| 2^i) := by
  intro j hj
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with hj|rfl
  · exact hs j hj
  · exact hi

def base (D : Dom) (s : Nat) (ls : List Nat) : Bool :=
  match ls with
  | [] => false
  | i::xs =>
    let a := ed D i
    let o := xs.map (ed D) ++ seed
    ls.all s.testBit && decide (a::o).Nodup && !admissible 4 o a

theorem base_dead {D H s ls} (coh : Coherent 4 H) (sub : seed ⊆ H)
    (hc : base D s ls = true) : Dead D H s := by
  intro full
  cases ls with
  | nil => simp [base] at hc
  | cons i xs =>
    simp only [base,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hc
    have elems : ∀ j ∈ i :: xs, ed D j ∈ H := fun j hj => full j (List.all_eq_true.mp hc.1.1 j hj)
    have v := coh (xs.map (ed D) ++ seed) (ed D i) hc.1.2 (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact elems i List.mem_cons_self
      · rcases List.mem_append.mp ht with hm|hs
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
          exact elems j (List.mem_cons_of_mem _ hj)
        · exact sub hs)
    simp [hc.2] at v

def H7 (D : Dom) (H : List Mask) := ∀ d < D.size, ∃ k < 7, ed D (7*d+k) ∈ H

theorem h7_block {R c H} (h : Hits R c H) : H7 (block R c) H := by
  intro d hd
  let D := block R c
  let q := D[d]
  have hq : D[d]? = some q := Array.getElem?_eq_getElem hd
  obtain ⟨t,ht,hm⟩ := h d q hq
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ht
  have hqmem : q ∈ R.map options ++ (FanoMRV.aPairs.erase c).map aOpts :=
    List.getElem_mem (l := R.map options ++ (FanoMRV.aPairs.erase c).map aOpts) hd
  have len : q.length = 7 := by
    rcases List.mem_append.mp hqmem with hl|hr
    · obtain ⟨e,_,he⟩ := List.mem_map.mp hl
      rw [← he]
      simp [options,ShanDenseSemantics.ALabels]
    · obtain ⟨e,_,he⟩ := List.mem_map.mp hr
      rw [← he]
      simp [aOpts,ShanDenseSemantics.FLabels]
  have hj7 : j < 7 := by omega
  have he : q[j]? = some t := List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩
  refine ⟨j,hj7,?_⟩
  change ed D (7*d+j) ∈ H
  simpa [ed,show (7*d+j)/7=d by omega,show (7*d+j)%7=j by omega,hq,he] using hm

inductive Rule where
  | atom (ls : List Nat)
  | split (d : Nat) (ns : Array Nat)

def step (D : Dom) (mask : Nat → Nat) (i : Nat) : Rule → Bool
  | .atom ls => base D (mask i) ls
  | .split d ns => d < D.size && (List.range 7).all (fun j =>
    match ns[j]? with
    | none => false
    | some k => k < i && ((mask k &&& (mask i ||| 2^(7*d+j))) == mask k))

theorem step_dead {D H mask i r} (coh : Coherent 4 H) (sub : seed ⊆ H) (h7 : H7 D H)
    (ih : ∀ k < i, Dead D H (mask k)) (hs : step D mask i r = true) : Dead D H (mask i) := by
  cases r with
  | atom xs => exact base_dead coh sub hs
  | split d ns =>
    intro full
    obtain ⟨hd,hall⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨j,hj,hH⟩ := h7 d (by simpa using hd)
    have w := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
    cases eq : ns[j]? with
    | none => simp [eq] at w
    | some k =>
      simp [eq] at w
      exact (ih k w.1) (full_sub w.2 (full_add full hH))

def bcheck (D : Dom) (m : Nat → Nat) (lo : Nat) (rs : List Rule) :=
  rs.zipIdx.all fun (r,k) => step D m (lo+k) r

def Prefix (D : Dom) (H : List Mask) (m : Nat → Nat) (hi : Nat) :=
  ∀ i < hi, Dead D H (m i)

theorem extend {D H m lo rs} (coh : Coherent 4 H) (sub : seed ⊆ H) (h7 : H7 D H)
    (hp : Prefix D H m lo) (hb : bcheck D m lo rs = true) : Prefix D H m (lo+rs.length) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i < lo
    · exact hp i h
    · let j := i-lo
      have hj : j < rs.length := by omega
      have he : lo+j=i := by omega
      have hm : (rs[j],j) ∈ rs.zipIdx :=
        List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
      apply step_dead coh sub h7 (fun k hk => ih k hk (by omega))
      rw [← he]
      exact List.all_eq_true.mp hb _ hm

theorem noFull_of_zero {D H} {m : Nat → Nat} {i : Nat} (hi : Dead D H (m i)) (z : m i = 0) : False := by
  rw [z] at hi
  exact hi (fun _ h => by simp at h)

#print axioms extend
end ShanDenseSearch.Fano2424.DAG
