import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschU3Norm
abbrev sideF (i : Label) : Prop := i.val ∈ paschF
private theorem two_iff (t : Mask) :
    hasTwoOn paschF t = true ↔ ∃ a b : Label, sideF a ∧ sideF b ∧ a ≠ b ∧ bit t a ∧ bit t b := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,hlt,h1,h2⟩ := hasTwoOn_true.mp h
    refine ⟨⟨i,(mem_paschF.mp hi).2⟩,⟨j,(mem_paschF.mp hj).2⟩,hi,hj,?_,h1,h2⟩
    intro e
    have ee := congrArg Fin.val e
    exact (Nat.ne_of_lt hlt) ee
  · rintro ⟨a,b,ha,hb,hn,h1,h2⟩
    have hne : a.val ≠ b.val := fun e => hn (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hasTwoOn_true.mpr ⟨_,ha,_,hb,h,h1,h2⟩
    · exact hasTwoOn_true.mpr ⟨_,hb,_,ha,h,h2,h1⟩

private theorem two_rename {f : Label → Label} (hf : Function.Injective f)
    (hh : ∀ i, sideF (f i) ↔ sideF i) (t : Mask) :
    hasTwoOn paschF (renameMask f t) = hasTwoOn paschF t := by
  apply Bool.eq_iff_iff.mpr
  rw [two_iff,two_iff]
  constructor
  · rintro ⟨a,b,ha,hb,hn,h1,h2⟩
    obtain ⟨j,hj,rfl⟩ := bit_rename.mp h1
    obtain ⟨k,hk,rfl⟩ := bit_rename.mp h2
    exact ⟨j,k,(hh j).mp ha,(hh k).mp hb,fun e => hn (congrArg f e),hj,hk⟩
  · rintro ⟨a,b,ha,hb,hn,h1,h2⟩
    exact ⟨f a,f b,(hh a).mpr ha,(hh b).mpr hb,fun e => hn (hf e),
      (bit_rename_at hf).mpr h1,(bit_rename_at hf).mpr h2⟩

theorem physical_relabel {m w v d d' : Nat} {H E : List Mask} (h : BBPhysical m 3 w v H [d] E)
    {f : Label → Label} (hf : Function.Injective f) (hs : Function.Surjective f)
    (aSide : ∀ i : Label, (f i).val ∈ paschA ↔ i.val ∈ paschA)
    (fSide : ∀ i, sideF (f i) ↔ sideF i)
    (sp : ((paschPartialSeed [d]).map (renameMask f)).Perm (paschPartialSeed [d']))
    (hd' : d' ∈ paschPureADomain) :
    BBPhysical m 3 w v (H.map (renameMask f)) [d'] (E.map (renameMask f)) := by
  let g := renameMask f
  have hb : ∀ x ∈ H, x < 2^14 := fun x hx => (h.triples x hx).1
  have pure {V : List Nat} (reflect : ∀ i : Label, (f i).val ∈ V ↔ i.val ∈ V)
      (hp : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ V) → t ∈ paschPartialSeed [d]) :
      ∀ t ∈ H.map g, (∀ x : Label, bit t x → x.val ∈ V) → t ∈ paschPartialSeed [d'] := by
    intro t ht hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    apply sp.mem_iff.mp
    apply List.mem_map.mpr
    refine ⟨x,hp _ hx ?_,rfl⟩
    intro i hi
    exact (reflect i).mp (hh _ ((bit_rename_at hf).mpr hi))
  have perm : (paschPartialSeed [d'] ++ E.map g).Perm (H.map g) := by
    exact (sp.symm.append (.refl _)).trans (by simpa [List.map_append,g] using h.perm.map g)
  refine ⟨rename_nodup hf hb h.nodup,?_,rename_linear hf h.linear,
      rename_noFour hf hb h.noFour,rename_remainderBound hf hb h.residue,
      rename_minDegree hf hs h.deg,perm,pure aSide h.pureA,pure fSide h.pureF,
      List.singleton_sublist.mpr hd',rfl,?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hf (h.triples _ hx)
  · simpa [List.countP_map,Function.comp_def,two_rename hf fSide] using h.countF
  · simpa [List.countP_map,Function.comp_def,two_rename hf fSide] using h.countA
  · simpa using h.edgeCount

#print axioms physical_relabel
end ShanDenseSemantics.PaschU3Norm

