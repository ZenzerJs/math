import B51FourMaskClause
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
open B50Common RainbowB49

theorem nodup_rows {rs : List (List Nat)} {cs : List Nat} (hn : rs.Nodup) (hc : cs.Nodup)
    (h : ∀ c∈cs,c<rs.length) : (cs.map (row rs)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp hc).imp_of_mem
    (fun ha hb hd he=>hd (row_inj hn (h _ ha) (h _ hb) he))

def coverage (pool : List Nat) (i : Nat) (cs : List Nat) : List Pick :=
  cs.flatMap (fun c=>(pool.filter (fun b=>b.testBit i)).map (fun b=>(c,b)))
theorem cover {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : Covers pool rs) {i : Nat} (hi : i<10) {cs : List Nat} (hs : cs.Nodup)
    (hr : ∀ c∈cs,c<4) (hn : canon.countP (fun b=>b.testBit i)<cs.length) :
    Sat (value pool rs) (mask pool (coverage pool i cs),0) := by
  have hr' (c : Nat) (hb : c∈cs) : c<rs.length := h.num ▸ hr c hb
  have hx : ∃ c∈cs, hasBit (row rs c) i=true := by
    apply Classical.byContradiction
    intro hh
    have hb (c : Nat) (hm : c∈cs) : hasBit (row rs c) i=false := by
      apply Bool.eq_false_iff.mpr
      exact fun hk=> hh ⟨c,hm,hk⟩
    have hsub : cs.map (row rs) ⊆ rs.filter (fun R=> !(hasBit R i)) := by
      rintro R hR
      obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hR
      exact List.mem_filter.mpr ⟨row_mem (hr' c hm),by simp [hb c hm]⟩
    have hh' := (nodup_rows h.distinctRows hs hr').length_le_of_subset hsub
    rw [List.length_map,←List.countP_eq_length_filter] at hh'
    exact (Nat.not_lt_of_ge (Nat.le_trans hh' (h.caps i hi))) hn
  obtain ⟨c,hm,hh⟩ := hx
  obtain ⟨b,hb,ht⟩ := List.any_eq_true.mp hh
  apply pos hc (p:=(c,b)) _ ⟨hr' c hm,hb⟩
  exact List.mem_flatMap.mpr ⟨c,hm,List.mem_map.mpr ⟨b,List.mem_filter.mpr
    ⟨hc _ (row_mem (hr' c hm)) hb,ht⟩,rfl⟩⟩

theorem same {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : Covers pool rs) {c b d : Nat} (hb : b∈pool) (hd : d∈pool) (hn : b≠d)
    (ho : overlap 10 b d≠0) : Sat (value pool rs) (0,mask pool [(c,b),(c,d)]) := by
  apply neg hc (by simp [hb,hd])
  intro H
  have x := H (c,b) (by simp)
  have y := H (c,d) (by simp)
  exact ho (h.matching _ (row_mem x.1) _ x.2 _ y.2 hn)

theorem shared {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : Covers pool rs) {c d b : Nat} (hb : b∈pool) (hn : c≠d) :
    Sat (value pool rs) (0,mask pool [(c,b),(d,b)]) := by
  apply neg hc (by simp [hb])
  intro H
  have x := H (c,b) (by simp)
  have y := H (d,b) (by simp)
  exact h.separate _ (row_mem x.1) _ (row_mem y.1)
    (fun eq=>hn (row_inj h.distinctRows x.1 y.1 eq)) b x.2 y.2

private theorem sum2 {α : Type} (f : α→Nat) {r s : α} {rs : List α}
    (hn : r≠s) (hr : r∈rs) (hs : s∈rs) : f r+f s≤(rs.map f).sum := by
  have one (x : α) (xs : List α) (hm : x∈xs) : f x≤(xs.map f).sum := by
    induction xs with
    | nil => simp at hm
    | cons z zs ih =>
      rcases List.mem_cons.mp hm with rr|in'
      · subst z; simp
      · have := ih in'; simp; omega
  induction rs with
  | nil => simp at hr
  | cons z zs ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · have := one s zs ((List.mem_cons.mp hs).resolve_left (Ne.symm hn)); simp; omega
    · rcases List.mem_cons.mp hs with rfl|hs
      · have := one r zs ((List.mem_cons.mp hr).resolve_left hn); simp; omega
      · have := ih hr hs; simp; omega

theorem lifts {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : Covers pool rs) {c d b f : Nat} (hb : b∈pool) (hf : f∈pool) (hn : c≠d)
    (hb3 : overlap 10 b b=3) (hf3 : overlap 10 f f=3) :
    Sat (value pool rs) (0,mask pool [(c,b),(d,f)]) := by
  apply neg hc (by simp [hb,hf])
  intro H
  have x := H (c,b) (by simp)
  have y := H (d,f) (by simp)
  let cost := fun R : List Nat => R.countP (fun b=>decide (overlap 10 b b=3))
  have hx : 0<cost (row rs c) := List.countP_pos_iff.mpr ⟨b,x.2,by simp [hb3]⟩
  have hy : 0<cost (row rs d) := List.countP_pos_iff.mpr ⟨f,y.2,by simp [hf3]⟩
  have hh := sum2 cost (fun he=>hn (row_inj h.distinctRows x.1 y.1 he)) (row_mem x.1) (row_mem y.1)
  have cap : (rs.map cost).sum≤1 := h.fewLifts
  omega

def bad (canon : List Nat) (ps : List Pick) : Bool :=
  let ms := ps.map Prod.snd
  let k := ps.length
  decide (bitsCovered ms>k+3) || canon.any (fun b=>decide (bitsCovered (ms++[b])>k+5))

theorem rainbow {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : Covers pool rs) {ps : List Pick} (hb : ∀ p∈ps,p.2∈pool) (hn : (ps.map Prod.fst).Nodup)
    (hlen : ps.length=3 ∨ ps.length=4) (hbad : bad canon ps=true) :
    Sat (value pool rs) (0,mask pool ps) := by
  apply neg hc hb
  intro H
  let phys := ps.map (fun p=>(row rs p.1,p.2))
  have hlen' : phys.length=ps.length := by simp [phys]
  have hbits : phys.map Prod.snd=ps.map Prod.snd := by simp [phys,List.map_map,Function.comp_def]
  have hp : GoodPicks rs phys := by
    constructor
    · have heq : phys.map Prod.fst=(ps.map Prod.fst).map (row rs) := by simp [phys,List.map_map,Function.comp_def]
      rw [heq]
      apply nodup_rows h.distinctRows hn
      intro c hmem
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hmem
      exact (H p hm).1
    · intro t ht
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ht
      exact ⟨row_mem (H p hm).1,(H p hm).2⟩
  have limits : bitsCovered (ps.map Prod.snd)≤ps.length+3 ∧
      ∀ b∈canon,bitsCovered (ps.map Prod.snd++[b])≤ps.length+5 := by
    rcases hlen with hh|hh
    · have ht := h.three phys hp (hlen'.trans hh)
      simpa [hbits,hh] using ht
    · have ht := h.four phys hp (hlen'.trans hh)
      simpa [hbits,hh] using ht
  rcases Bool.or_eq_true_iff.mp hbad with hh|hh
  · exact (Nat.not_lt_of_ge limits.1) (decide_eq_true_eq.mp hh)
  · obtain ⟨b,hb,hx⟩ := List.any_eq_true.mp hh
    exact (Nat.not_lt_of_ge (limits.2 b hb)) (decide_eq_true_eq.mp hx)

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
