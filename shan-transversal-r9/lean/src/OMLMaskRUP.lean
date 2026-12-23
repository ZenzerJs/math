import Std
set_option autoImplicit false
namespace OML.MaskRUP

structure Clause where
  pos : Nat
  neg : Nat
deriving Inhabited,DecidableEq

def Holds (v : Nat → Prop) (c : Clause) : Prop :=
  (∃ i,c.pos.testBit i=true ∧ v i) ∨ (∃ i,c.neg.testBit i=true ∧ ¬v i)
def Prefix (v : Nat → Prop) (db : Nat → Clause) (n : Nat) : Prop :=
  ∀ i<n, Holds v (db i)
def allOn (v : Nat → Prop) (s : Nat) : Prop := ∀ i,s.testBit i=true → v i
def sub (a b : Nat) : Bool := (a &&& b) == a

theorem ofMaskSat {v p n : Nat} (h : v &&& p ≠ 0 ∨ v &&& n ≠ n) :
    Holds (fun i => v.testBit i=true) ⟨p,n⟩ := by
  classical
  rcases h with h|h
  · left
    apply Classical.byContradiction; intro hn
    apply h; apply Nat.eq_of_testBit_eq; intro i
    by_cases hp : p.testBit i=true
    · have hv : v.testBit i=false := Bool.eq_false_iff.mpr (fun e=>hn ⟨i,hp,e⟩)
      simp [hv]
    · simp [Bool.eq_false_iff.mpr hp]
  · right
    apply Classical.byContradiction; intro hn
    apply h; apply Nat.eq_of_testBit_eq; intro i
    by_cases hh : n.testBit i=true
    · have hv : v.testBit i=true := Classical.byContradiction (fun e=>hn ⟨i,hh,e⟩)
      simp [hv,hh]
    · simp [Bool.eq_false_iff.mpr hh]

private theorem bit_sub {a b i : Nat} (h : sub a b=true) (ha : a.testBit i=true) :
    b.testBit i=true := by
  have e : a &&& b = a := beq_iff_eq.mp h
  have t := congrArg (fun n : Nat => n.testBit i) e
  simpa [ha] using t

private theorem orAt {a i j : Nat} (h : (a ||| 2^i).testBit j=true) :
    a.testBit j=true ∨ i=j := by
  simpa only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,decide_eq_true_eq] using h

private theorem add_on {v : Nat → Prop} {s i : Nat} (h : allOn v s) (hi : v i) :
    allOn v (s ||| 2^i) := by
  intro j hj
  rcases orAt hj with hh|rfl
  · exact h j hh
  · exact hi

private theorem unitP {v : Nat → Prop} {t f i : Nat} {c : Clause}
    (ch : Holds v c) (ht : allOn v t) (hf : allOn (fun i=>¬v i) f)
    (hp : sub c.pos (f ||| 2^i)=true) (hn : sub c.neg t=true) : v i := by
  rcases ch with ⟨j,hj,hv⟩|⟨j,hj,hv⟩
  · rcases orAt (bit_sub hp hj) with hh|rfl
    · exact ((hf j hh) hv).elim
    · exact hv
  · exact (hv (ht j (bit_sub hn hj))).elim

private theorem unitN {v : Nat → Prop} {t f i : Nat} {c : Clause}
    (ch : Holds v c) (ht : allOn v t) (hf : allOn (fun i=>¬v i) f)
    (hp : sub c.pos f=true) (hn : sub c.neg (t ||| 2^i)=true) : ¬v i := by
  rcases ch with ⟨j,hj,hv⟩|⟨j,hj,hv⟩
  · exact ((hf j (bit_sub hp hj)) hv).elim
  · rcases orAt (bit_sub hn hj) with hh|rfl
    · exact (hv (ht j hh)).elim
    · exact hv

private theorem inconsistent {v : Nat → Prop} {t f : Nat} {c : Clause}
    (ch : Holds v c) (ht : allOn v t) (hf : allOn (fun i=>¬v i) f)
    (hp : sub c.pos f=true) (hn : sub c.neg t=true) : False := by
  rcases ch with ⟨j,hj,hv⟩|⟨j,hj,hv⟩
  · exact hf j (bit_sub hp hj) hv
  · exact hv (ht j (bit_sub hn hj))

/-- Each 32-bit instruction contains a 10-bit unit code and a 22-bit prior clause index.
0 = contradiction; 2*j+1 = force j true; 2*j+2 = force j false. -/
def run (db : Nat → Clause) (i : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | fuel+1,data,t,f =>
    let k := (data >>> 10) &&& 4194303
    let a := data &&& 1023
    let c := db k
    k < i &&
      (if a=0 then sub c.pos f && sub c.neg t
       else
         let j := (a-1)/2
         if a%2=1 then
           sub c.pos (f ||| 2^j) && sub c.neg t && run db i fuel (data >>> 32) (t ||| 2^j) f
         else
           sub c.pos f && sub c.neg (t ||| 2^j) && run db i fuel (data >>> 32) t (f ||| 2^j))

theorem run_sound {v : Nat → Prop} {db : Nat → Clause} {i fuel data t f : Nat}
    (pre : Prefix v db i) (ht : allOn v t) (hf : allOn (fun j=>¬v j) f)
    (ok : run db i fuel data t f=true) : False := by
  induction fuel generalizing data t f with
  | zero => simp [run] at ok
  | succ fuel ih =>
    change ((decide (((data >>> 10) &&& 4194303) < i)) && _) = true at ok
    obtain ⟨hk,ok⟩ := Bool.and_eq_true_iff.mp ok
    have hC := pre _ (decide_eq_true_eq.mp hk)
    dsimp only at ok
    split at ok
    · obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp ok
      exact inconsistent hC ht hf p n
    · split at ok
      · obtain ⟨pn,h⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp pn
        exact ih (add_on ht (unitP hC ht hf p n)) hf h
      · obtain ⟨pn,h⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp pn
        exact ih ht (add_on hf (unitN hC ht hf p n)) h

def check (db : Nat → Clause) (i fuel data : Nat) : Bool :=
  run db i fuel data (db i).neg (db i).pos

theorem check_sound {v : Nat → Prop} {db : Nat → Clause} {i n d : Nat}
    (prev : Prefix v db i) (ok : check db i n d=true) : Holds v (db i) := by
  classical
  apply Classical.byContradiction; intro hn
  exact run_sound prev
    (fun j h => Classical.byContradiction (fun hj => hn (.inr ⟨j,h,hj⟩)))
    (fun j h hj => hn (.inl ⟨j,h,hj⟩)) ok

def batch (db : Nat → Clause) (lo : Nat) (p : Array (Nat × Nat)) : Bool :=
  (List.range p.size).all (fun j => let (n,d) := p[j]?.getD (0,0); check db (lo+j) n d)

theorem extend {v : Nat→Prop} {db : Nat→Clause} {lo : Nat} {p : Array (Nat × Nat)}
    (H : Prefix v db lo) (ok : batch db lo p=true) : Prefix v db (lo+p.size) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hx : i<lo
    · exact H i hx
    · let j := i-lo
      have hj : j < p.size := by omega
      have eq : lo+j=i := by omega
      have okj := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
      rcases e : (p[j]?.getD (0,0)) with ⟨n,d⟩
      change (let (n,d) := (p[j]?.getD (0,0)); check db (lo+j) n d) = true at okj
      rw [e,eq] at okj
      exact check_sound (fun k hk=>ih k hk (by omega)) okj

theorem empty_false {v : Nat→Prop} (h : Holds v ⟨0,0⟩) : False := by
  rcases h with ⟨i,hi,_⟩|⟨i,hi,_⟩ <;> simp at hi

#print axioms ofMaskSat
#print axioms extend
end OML.MaskRUP
