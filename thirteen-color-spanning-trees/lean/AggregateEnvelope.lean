import Std
import LocalEnvelope
import RankDeficit
open ListNormalize LocalEnvelope
namespace AggregateEnvelope
def p (h : Int) : Rat := 3*recip (4*h)+recip (h+5)
def q (h : Int) : Rat := 3*recip (4*h)+recip (h+4)-recip 2

theorem clearDenom (h : Int) (hh : 2≤h) :
    (RankDeficit.D h:Rat)*p h=(RankDeficit.P h:Rat) ∧
    (RankDeficit.D h:Rat)*q h=(RankDeficit.Q h:Rat) := by
  let a : Rat := ((4*h:Int):Rat)
  let b : Rat := ((h+4:Int):Rat)
  let c : Rat := ((h+5:Int):Rat)
  have ap : 0<a := by unfold a; exact_mod_cast (show 0<4*h by omega)
  have bp : 0<b := by unfold b; exact_mod_cast (show 0<h+4 by omega)
  have cp : 0<c := by unfold c; exact_mod_cast (show 0<h+5 by omega)
  have ac := Rat.mul_inv_cancel a (Rat.ne_of_gt ap)
  have bc := Rat.mul_inv_cancel b (Rat.ne_of_gt bp)
  have cc := Rat.mul_inv_cancel c (Rat.ne_of_gt cp)
  have tc := Rat.mul_inv_cancel (2:Rat) (by decide)
  have hd : (RankDeficit.D h:Rat)=2*a*b*c := by
    unfold RankDeficit.D a b c
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat]
    grind
  have za : (RankDeficit.D h:Rat)*recip (4*h) = 2*b*c := by
    rw [hd]
    change (2*a*b*c)*a⁻¹=2*b*c
    calc
      _ = (a*a⁻¹)*2*b*c := by grind
      _ = _ := by rw [ac,Rat.one_mul]
  have zb : (RankDeficit.D h:Rat)*recip (h+4) = 2*a*c := by
    rw [hd]
    change (2*a*b*c)*b⁻¹=2*a*c
    calc
      _ = (b*b⁻¹)*2*a*c := by grind
      _ = _ := by rw [bc,Rat.one_mul]
  have zc : (RankDeficit.D h:Rat)*recip (h+5) = 2*a*b := by
    rw [hd]
    change (2*a*b*c)*c⁻¹=2*a*b
    calc
      _ = (c*c⁻¹)*2*a*b := by grind
      _ = _ := by rw [cc,Rat.one_mul]
  have zt : (RankDeficit.D h:Rat)*recip 2 = a*b*c := by
    rw [hd]
    change (2*a*b*c)*(2:Rat)⁻¹=a*b*c
    calc
      _ = ((2:Rat)*(2:Rat)⁻¹)*a*b*c := by grind
      _ = _ := by rw [tc,Rat.one_mul]
  constructor
  · unfold p
    have he : (RankDeficit.D h:Rat)*(3*recip (4*h)+recip (h+5)) =
          3*((RankDeficit.D h:Rat)*recip (4*h))+(RankDeficit.D h:Rat)*recip (h+5) := by grind
    rw [he,za,zc]
    unfold a b c RankDeficit.P
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat]
    grind
  · unfold q
    have he : (RankDeficit.D h:Rat)*(3*recip (4*h)+recip (h+4)-recip 2) =
         3*((RankDeficit.D h:Rat)*recip (4*h))+(RankDeficit.D h:Rat)*recip (h+4)-(RankDeficit.D h:Rat)*recip 2 := by grind
    rw [he,za,zb,zt]
    unfold a b c RankDeficit.Q
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat]
    grind

theorem weightedRatStrict (h t : Int) (hh : 2≤h) (ht : 0≤t) (hc : t≤12*h) :
    (t:Rat)*p h+((13*h+2-t:Int):Rat)*q h<21 := by
  have hp := clearDenom h hh
  have hd : (0:Rat)<(RankDeficit.D h:Rat) := by
    exact_mod_cast RankDeficit.denominator_pos h hh
  have he := Rat.intCast_lt_intCast.mpr (RankDeficit.weighted_deficit_strict h t hh ht hc)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at he
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt hd)
  calc
    (RankDeficit.D h:Rat)*((t:Rat)*p h+((13*h+2-t:Int):Rat)*q h) =
        (t:Rat)*((RankDeficit.D h:Rat)*p h)+((13*h+2-t:Int):Rat)*((RankDeficit.D h:Rat)*q h) := by grind
    _ = (t:Rat)*(RankDeficit.P h:Rat)+((13*h+2-t:Int):Rat)*(RankDeficit.Q h:Rat) := by rw [hp.1,hp.2]
    _ < (RankDeficit.D h:Rat)*21 := by grind

def admissible (h : Int) (xs : List Int) : Prop :=
  4≤xs.length ∧ xs.length≤13 ∧ bounded (4*h) xs ∧ 13*h+1+(xs.length:Int)≤xs.sum
def lowCount (rows : List (List Int)) : Nat := (rows.filter (fun xs => xs.length==4)).length
def total (rows : List (List Int)) : Rat := (rows.map deficiency).sum

theorem sumEnvelope (h : Int) (hh : 2≤h) (rows : List (List Int))
    (ha : ∀ xs∈rows, admissible h xs) :
    total rows≤(lowCount rows:Rat)*p h+((rows.length:Rat)-(lowCount rows:Rat))*q h := by
  induction rows with
  | nil => simp [total,lowCount]; grind
  | cons xs rest ih =>
    have had:=ha xs (by simp)
    have hr:=ih (by intro ys hm; exact ha ys (by simp [hm]))
    by_cases h4 : xs.length=4
    · have hx:=localFour h xs hh h4 had.2.2.1 had.2.2.2
      change deficiency xs≤p h at hx
      simp [total,lowCount,h4,Rat.natCast_add] at hr ⊢
      grind
    · have hx:=localHigh h xs hh (by have h:=had.1; omega) had.2.1 had.2.2.1 had.2.2.2
      change deficiency xs≤q h at hx
      simp [total,lowCount,h4,Rat.natCast_add] at hr ⊢
      grind

theorem listContradiction (h : Int) (hh : 2≤h) (rows : List (List Int))
    (ha : ∀ xs∈rows, admissible h xs) (hn : (rows.length:Int)=13*h+2)
    (ht : (lowCount rows:Int)≤12*h) (hlower : 21≤total rows) : False := by
  have h1 := sumEnvelope h hh rows ha
  have h2 := weightedRatStrict h (lowCount rows:Int) hh (by omega) ht
  have h3 : ((rows.length:Rat)-(lowCount rows:Rat)) = ((13*h+2-(lowCount rows:Int)):Int) := by
    have hn' : (rows.length:Rat)=((13*h+2:Int):Rat) := by exact_mod_cast hn
    rw [hn']
    simp [Rat.intCast_sub,Rat.intCast_natCast]
  rw [h3] at h1
  simp only [Rat.intCast_natCast] at h2
  grind

#print axioms clearDenom
#print axioms weightedRatStrict
#print axioms sumEnvelope
#print axioms listContradiction
end AggregateEnvelope
