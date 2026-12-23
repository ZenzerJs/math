import Fano2424Packed
namespace ShanDenseSearch.Fano2424.Fast
open DAG

def el (E i : Nat) := (E >>> (14*i)) &&& 16383
def eco (D : Dom) (E : Nat) := (List.range 134).all fun i =>
  el E i == (if i < 128 then ed D i else seed.getD (i-128) 0)
def okix (s i : Nat) := if i < 128 then s.testBit i else decide (i<134)
theorem member {D E H s i} (eok : eco D E = true) (sub : seed ⊆ H)
    (full : Full D H s) (ok : okix s i = true) : el E i ∈ H := by
  by_cases h : i < 128
  · have q := List.all_eq_true.mp eok i (List.mem_range.mpr (by omega))
    simp [h] at q
    rw [q]; exact full i (by simpa [okix,h] using ok)
  · have b : i < 134 := by simpa [okix,h] using ok
    have q := List.all_eq_true.mp eok i (List.mem_range.mpr b)
    simp [h] at q
    rw [q]
    have hl : i-128 < seed.length := by change i-128<6; omega
    exact sub (by simp [List.getElem?_eq_getElem hl,List.getElem_mem])

def direct (E s : Nat) (ls : List Nat) : Bool :=
  match ls with
  | [] => false
  | i::xs => let a := el E i; let o := xs.map (el E)
             ls.all (okix s) && decide (a::o).Nodup && !admissible 4 o a

theorem direct_dead {D E H s ls} (eok : eco D E = true) (coh : Coherent 4 H)
    (sub : seed ⊆ H) (hc : direct E s ls = true) : Dead D H s := by
  intro full
  cases ls with
  | nil => simp [direct] at hc
  | cons i xs =>
    simp only [direct,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hc
    have elem : ∀ j ∈ i :: xs, el E j ∈ H :=
      fun j hj => member eok sub full (List.all_eq_true.mp hc.1.1 j hj)
    have v := coh (xs.map (el E)) (el E i) hc.1.2 (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact elem i List.mem_cons_self
      · obtain ⟨a,hm,rfl⟩ := List.mem_map.mp ht
        exact elem a (List.mem_cons_of_mem _ hm))
    simp [hc.2] at v

def ptr (T : Array Nat) (i : Nat) : Nat :=
 ((T.getD (i >>> 8) 0) >>> (128*(i &&& 255))) &&& 340282366920938463463374607431768211455

def xi (r j : Nat) := (r >>> (2+8*j)) &&& 255
def step (n E : Nat) (m : Nat → Nat) (i r : Nat) : Bool :=
  if r.testBit 0 then
    let d := (r >>> 1) &&& 31
    d < n && (List.range 7).all (fun j =>
      let k := (r >>> (6+20*j)) &&& 1048575
      k < i && ((m k &&& (m i ||| 2^(7*d+j))) == m k))
  else direct E (m i) (if r.testBit 1 then [xi r 0, xi r 1, xi r 2, xi r 3] else [xi r 0, xi r 1])

theorem step_sound {D E H m i r} (eok : eco D E = true) (coh : Coherent 4 H)
    (sub : seed ⊆ H) (h7 : H7 D H) (ih : ∀ k<i, Dead D H (m k))
    (h : step D.size E m i r = true) : Dead D H (m i) := by
  unfold step at h
  split at h
  · intro full
    obtain ⟨hd,hh⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨j,hj,hH⟩ := h7 _ (by simpa using hd)
    have b := List.all_eq_true.mp hh j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
    exact ih _ b.1 (full_sub b.2 (full_add full hH))
  · exact direct_dead eok coh sub h

def batch (n E : Nat) (m : Nat → Nat) (lo len data : Nat) :=
  (List.range len).all fun k => step n E m (lo+k) ((data >>> (148*k)) &&& 356811923176489970264571492362373784095686655)

theorem extend {D E H m lo len data} (eok : eco D E = true) (coh : Coherent 4 H)
  (sub : seed ⊆ H) (h7 : H7 D H) (hp : Prefix D H m lo)
  (h : batch D.size E m lo len data = true) : Prefix D H m (lo+len) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases b : i < lo
    · exact hp i b
    · let j := i-lo
      have hj : j < len := by omega
      have he : lo+j=i := by omega
      apply step_sound eok coh sub h7 (fun k hk => ih k hk (by omega))
      rw [← he]
      exact List.all_eq_true.mp h j (List.mem_range.mpr hj)
#print axioms extend
end ShanDenseSearch.Fano2424.Fast
