import B51FourAnchorSorted
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
open B50Common RainbowB49
def coord (P : List Nat) (i : Nat) := P[i]?.getD 10

structure Sym (pool canon P : List Nat) (f g : Nat→Nat) : Prop where
  coords : P.Perm (List.range 10)
  canIn : canon⊆pool
  bnd : ∀ m∈pool,m<1024
  closed : ∀ m∈pool,f m∈pool
  back : ∀ m∈pool,g (f m)=m
  bits : ∀ m∈pool,∀ j, j<10 → (f m).testBit j=m.testBit (coord P j)
  fixed : (canon.map f).Perm canon

theorem coord_lt {pool canon P : List Nat} {f g : Nat→Nat} (h : Sym pool canon P f g)
    {i : Nat} (hi : i<10) : coord P i<10 := by
  have hl := h.coords.length_eq
  have hP : i<P.length := by simpa using (show i<(List.range 10).length by simp [hi]) |> fun w=>hl ▸ w
  simp only [coord,List.getElem?_eq_getElem hP,Option.getD_some]
  exact List.mem_range.mp (h.coords.subset (List.getElem_mem hP))

theorem coord_range {P : List Nat} (h : P.Perm (List.range 10)) :
    ((List.range 10).map (coord P)).Perm (List.range 10) := by
  have hLen : P.length=10 := h.length_eq.trans List.length_range
  have heq : (List.range 10).map (coord P)=P := by
    apply List.ext_getElem (by simp [hLen])
    intro i _ hi
    simp [coord,List.getElem?_eq_getElem hi]
  rw [heq]; exact h

theorem reflabel_count {P : List Nat} (h : P.Perm (List.range 10)) (F G : Nat→Bool)
    (eq : ∀ i,i<10 → F i=G (coord P i)) :
    (List.range 10).countP F=(List.range 10).countP G := by
  calc
    _ = (List.range 10).countP (G ∘ coord P) := List.countP_congr
      (fun a ha=>congrArg (·=true) (eq a (List.mem_range.mp ha)) |> Iff.of_eq)
    _ = ((List.range 10).map (coord P)).countP G := List.countP_map.symm
    _ = _ := (coord_range h).countP_eq _

private theorem o_bits (n a b : Nat) :
    overlap n a b=(List.range n).countP (fun i=>a.testBit i && b.testBit i) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [overlap,List.range_succ_eq_map,List.countP_cons,List.countP_map,ih,Nat.testBit_zero,Nat.testBit_zero]
    have eq : ((fun i=>a.testBit i && b.testBit i) ∘ Nat.succ) =
        (fun i=>(a/2).testBit i && (b/2).testBit i) := by
      funext i; simp only [Function.comp_apply,Nat.testBit_succ]
    rw [eq]
    by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb,Nat.add_comm]

theorem sym_overlap {pool canon P : List Nat} {f g : Nat→Nat} (s : Sym pool canon P f g)
    {a b : Nat} (ha : a∈pool) (hb : b∈pool) : overlap 10 (f a) (f b)=overlap 10 a b := by
  rw [o_bits,o_bits]
  exact reflabel_count s.coords _ _ (fun i hi=>by simp only [s.bits _ ha _ hi,s.bits _ hb _ hi])

theorem sym_hit {pool canon P : List Nat} {f g : Nat→Nat} (s : Sym pool canon P f g)
    {a : List Nat} (ha : a⊆pool) {i : Nat} (hi : i<10) :
    hasBit (a.map f) i=hasBit a (coord P i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasBit,List.any_map,List.any_eq_true,Function.comp_apply]
  exact exists_congr (fun b=>and_congr_right (fun hb=>Iff.of_eq (congrArg (·=true) (s.bits b (ha hb) i hi))))

theorem sym_covered {pool canon P : List Nat} {f g : Nat→Nat} (s : Sym pool canon P f g)
    {a : List Nat} (ha : a⊆pool) : bitsCovered (a.map f)=bitsCovered a :=
  reflabel_count s.coords _ _ (fun _ hi=>sym_hit s ha hi)

theorem map_back {pool canon P : List Nat} {f g : Nat→Nat} (s : Sym pool canon P f g)
    {a : List Nat} (ha : a⊆pool) : (a.map f).map g=a := by
  rw [List.map_map]
  conv => rhs; rw [←List.map_id a]
  exact List.map_congr_left (fun m hm=>s.back m (ha hm))

theorem rowBack {pool canon P : List Nat} {f g : Nat→Nat} (s : Sym pool canon P f g)
    {rs : List (List Nat)} (hc : Covers pool rs) {R : List Nat} (hR : R∈rs.map (List.map f)) :
    R.map g∈rs ∧ (R.map g).map f=R := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
  rw [map_back s (hc _ hr)]
  exact ⟨hr,rfl⟩

theorem goodBack {pool canon P : List Nat} {f g : Nat→Nat} (s : Sym pool canon P f g)
    {rs : List (List Nat)} (hc : Covers pool rs) {ps : List (List Nat×Nat)}
    (hp : GoodPicks (rs.map (List.map f)) ps) :
    let p := ps.map (fun q=>(q.1.map g,g q.2))
    GoodPicks rs p ∧ (p.map Prod.snd).map f=ps.map Prod.snd ∧ p.map Prod.snd ⊆pool := by
  let p := ps.map (fun q=>(q.1.map g,g q.2))
  have hx (q : List Nat×Nat) (hq : q∈ps) :
      q.1.map g∈rs ∧ g q.2∈q.1.map g ∧ f (g q.2)=q.2 := by
    obtain ⟨hR,hm⟩ := hp.2 _ hq
    obtain ⟨a,ha,hf⟩ := List.mem_map.mp hR
    have hm' : q.2∈a.map f := hf ▸ hm
    obtain ⟨m,hm',hf'⟩ := List.mem_map.mp hm'
    exact ⟨(rowBack s hc hR).1,List.mem_map_of_mem hm,by rw [←hf',s.back m (hc _ ha hm')]⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change (p.map Prod.fst).Nodup
    have hp' : p.map Prod.fst=(ps.map Prod.fst).map (List.map g) := by simp [p,List.map_map,Function.comp_def]
    rw [hp',List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hp.1).imp_of_mem
    intro a b ha hb hn he
    obtain ⟨x,hx,ha⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,hb⟩ := List.mem_map.mp hb
    subst a; subst b
    have q := congrArg (List.map f) he
    rw [(rowBack s hc (hp.2 x hx).1).2,(rowBack s hc (hp.2 y hy).1).2] at q
    exact hn q
  · intro q hq
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hq
    exact ⟨(hx _ hx').1,(hx _ hx').2.1⟩
  · simp only [List.map_map]
    exact List.map_congr_left (fun m hm=>(hx m hm).2.2)
  · rintro b hb
    obtain ⟨_,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hq
    exact hc _ (hx _ hx').1 (hx _ hx').2.1
theorem sym_anchor {pool canon P : List Nat} {f g : Nat→Nat} (s : Sym pool canon P f g)
    {rs : List (List Nat)} (h : AnchorSpec canon rs) (hc : Covers pool rs) :
    AnchorSpec canon (rs.map (List.map f)) := by
  have inj {a b : Nat} (ha : a∈pool) (hb : b∈pool) (he : f a=f b) : a=b :=
    (s.back a ha).symm.trans ((congrArg g he).trans (s.back b hb))
  have atIdx {i : Nat} (hi : i<10) :
      canon.countP (fun x=>x.testBit i)=canon.countP (fun x=>x.testBit (coord P i)) := by
    rw [←s.fixed.countP_eq, List.countP_map]
    apply List.countP_congr
    intro m hm
    rw [Function.comp_apply,s.bits m (s.canIn hm) i hi]
  have caps {i : Nat} (hi : i<10) :
      (rs.map (List.map f)).countP (fun R=> !(hasBit R i)) ≤ canon.countP (fun m=>m.testBit i) := by
    rw [atIdx hi,List.countP_map]
    have haveEq : rs.countP ((fun R=> !(hasBit R i)) ∘ List.map f)= rs.countP (fun r=> !(hasBit r (coord P i))) := by
      apply List.countP_congr
      intro m hm
      rw [Function.comp_apply,sym_hit s (hc _ hm) hi]
    rw [haveEq]
    exact h.caps _ (coord_lt s hi)
  have rainbowLim {ps : List (List Nat×Nat)} (hp : GoodPicks (rs.map (List.map f)) ps)
      (hl : ps.length=3 ∨ ps.length=4) :
      bitsCovered (ps.map Prod.snd)≤ps.length+3 ∧
      ∀ b∈canon,bitsCovered (ps.map Prod.snd++[b])≤ps.length+5 := by
    let p := ps.map (fun q=>(q.1.map g,g q.2))
    have pL : p.length=ps.length := by simp [p]
    obtain ⟨hpp,heq,hpool⟩ := goodBack s hc hp
    change GoodPicks rs p at hpp
    change (p.map Prod.snd).map f=ps.map Prod.snd at heq
    change p.map Prod.snd⊆pool at hpool
    have hm : bitsCovered (p.map Prod.snd)≤ps.length+3 ∧
        ∀ b∈canon,bitsCovered (p.map Prod.snd++[b])≤ps.length+5 := by
      rcases hl with hh|hh
      · simpa [hh] using h.three p hpp (pL.trans hh)
      · simpa [hh] using h.four p hpp (pL.trans hh)
    refine ⟨?_,?_⟩
    · rw [←heq,sym_covered s hpool]; exact hm.1
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (s.fixed.symm.subset hb)
      have hp' : p.map Prod.snd++[a]⊆pool := by
        intro d hd
        rcases List.mem_append.mp hd with x|x
        · exact hpool x
        · have := List.mem_singleton.mp x; exact this ▸ s.canIn ha
      have he : (p.map Prod.snd++[a]).map f=ps.map Prod.snd++[f a] := by simp [heq]
      rw [←he,sym_covered s hp']
      exact hm.2 a ha
  constructor
  · simpa using h.num
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp h.distinctRows).imp_of_mem
    intro a b ha hb hn he
    exact hn ((map_back s (hc _ ha)).symm.trans ((congrArg (List.map g) he).trans (map_back s (hc _ hb))))
  · intro R hr
    obtain ⟨r,hrold,rfl⟩ := List.mem_map.mp hr
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (h.blocksUnique _ hrold)).imp_of_mem
      (fun ha hb hn he=>hn (inj (hc _ hrold ha) (hc _ hrold hb) he))
  · intro R hr b hb
    obtain ⟨r,hrold,rfl⟩ := List.mem_map.mp hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have aa := hc _ hrold ha
    refine ⟨s.bnd _ (s.closed _ aa),?_⟩
    rw [sym_overlap s aa aa]
    rcases (h.admissible _ hrold _ ha).2 with ⟨hs,hm⟩|⟨hs,hm⟩
    · left
      refine ⟨hs,?_⟩
      intro b hb
      obtain ⟨c,hc',rfl⟩ := List.mem_map.mp (s.fixed.symm.subset hb)
      rw [sym_overlap s aa (s.canIn hc')]; exact hm _ hc'
    · exact Or.inr ⟨s.fixed.subset (List.mem_map_of_mem hs),hm⟩
  · intro R hr a ha b hb hn
    obtain ⟨r,hrold,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    rw [sym_overlap s (hc _ hrold hx) (hc _ hrold hy)]
    exact h.matching _ hrold _ hx _ hy (fun eq=>hn (congrArg f eq))
  · intro R hr S hs hn b hb hm
    obtain ⟨r,hrold,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    obtain ⟨y,hy,heq⟩ := List.mem_map.mp hm
    have eq := inj (hc _ ht hy) (hc _ hrold hx) heq
    subst y
    exact h.separate _ hrold _ ht (fun eq=>hn (congrArg (List.map f) eq)) x hx hy
  · exact fun _ hi=>caps hi
  · intro i hi hz r hr
    have le := caps hi
    rw [hz] at le
    have hh := List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero le) r hr
    cases he : hasBit r i <;> simp_all
  · rw [List.map_map]
    have he (r : List Nat) (hr : r∈rs) :
        (r.map f).countP (fun b=>decide (overlap 10 b b=3))=r.countP (fun b=>decide (overlap 10 b b=3)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro m hm
      rw [Function.comp_apply,sym_overlap s (hc _ hr hm) (hc _ hr hm)]
    simp only [Function.comp_def]
    rw [List.map_congr_left (fun a ha=>he a ha)]
    exact h.fewLifts
  · intro p hp hl; simpa [hl] using rainbowLim hp (Or.inl hl)
  · intro p hp hl; simpa [hl] using rainbowLim hp (Or.inr hl)
#print axioms sym_anchor
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
