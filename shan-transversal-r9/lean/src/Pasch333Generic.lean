import WeightedAvoid
namespace ShanDenseSemantics.Pasch333Cert
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
inductive Cert where
 | dead (t : Nat) (w : List Nat)
 | step (i : Nat) (children : List (Nat × Cert))
deriving Inhabited
def ver (dom : List (List Nat)) : Nat → List Nat → Cert → Bool
 | 0, _, _ => false
 | _+1, old, .dead t w => old.contains t && w.all old.contains && decide ((t::w).Nodup) && !admissible 4 w t
 | n+1, old, .step i kids =>
    (dom[i]?).any fun q => q.all fun x => kids.any fun (y,c) => y == x && ver dom n (x::old) c
theorem sound {dom : List (List Nat)} {H : List Nat} (coh : Coherent 4 H)
    (fill : ∀ q ∈ dom, ∃ x ∈ q, x ∈ H) {n old c}
    (v : ver dom n old c = true) (sub : old ⊆ H) : False := by
  induction n generalizing old c with
  | zero => simp [ver] at v
  | succ n ih =>
    cases c with
    | dead t w =>
      simp only [ver,Bool.and_eq_true_iff,List.contains_iff_mem,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at v
      obtain ⟨⟨⟨ht,hw⟩,hnd⟩,bad⟩ := v
      have ok := coh w t hnd (List.cons_subset.mpr ⟨sub ht,fun a ha => sub (hw a ha)⟩)
      simp [ok] at bad
    | step i kids =>
      simp only [ver] at v
      cases e : dom[i]? with
      | none => simp [e] at v
      | some q =>
        have hit := (List.getElem?_eq_some_iff.mp e)
        obtain ⟨x,hx,hH⟩ := fill q (by obtain ⟨hi,rfl⟩ := hit; exact List.getElem_mem hi)
        have v' : q.all (fun x => kids.any (fun yz => yz.1 == x && ver dom n (x::old) yz.2)) = true := by simpa [e] using v
        obtain ⟨⟨y,k⟩,_,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp v' x hx)
        obtain ⟨_,vc⟩ := Bool.and_eq_true_iff.mp good
        exact ih vc (List.cons_subset.mpr ⟨hH,sub⟩)
def old : List Nat := paschPartialSeed [193] ++ [8456,4616,3080]
def dom : List (List Nat) := [[273,529,1041,2065,4113,8209],[289,545,1057,2081,4129,8225],[274,530,1042,2066,4114,8210],[290,546,1058,2082,4130,8226],[322,578,1090,2114,4162,8258],[386,642,1154,2178,4226,8322],[276,532,1044,2068,4116,8212],[292,548,1060,2084,4132,8228],[324,580,1092,2116,4164,8260],[388,644,1156,2180,4228,8324],[336,592,1104,2128,4176,8272],[400,656,1168,2192,4240,8336],[352,608,1120,2144,4192,8288],[416,672,1184,2208,4256,8352]]
def restKeys (q : List Nat) : List WKey := (dom.erase q).map fun r => (1,r)
def fillChecks (q : List Nat) := enoughAvoid [193] old q 1 (restKeys q) && cliques old ((restKeys q).map Prod.snd) && (weight (restKeys q) < 14)
theorem fillAll {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E) (hs : old ⊆ H) (cc : dom.all fillChecks = true) :
    ∀ q ∈ dom, ∃ x ∈ q, x ∈ H := by
  intro q hq
  apply Classical.byContradiction
  intro hn
  have hh := List.all_eq_true.mp cc q hq
  obtain ⟨hh,hw⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨en,cl⟩ := Bool.and_eq_true_iff.mp hh
  have cap := physical_weighted_avoid_cap h (by decide +kernel : old.Nodup) hs (ban:=q)
    (fun t ht hH => hn ⟨t,ht,hH⟩) en cl
  have hw' : weight (restKeys q) < 14 := of_decide_eq_true hw
  omega
#print axioms sound
end ShanDenseSemantics.Pasch333Cert
