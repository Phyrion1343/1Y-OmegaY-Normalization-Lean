import ScaleFace

/-!
The reverse inclusion. At an earlier endpoint use the old root column, except inside the gap where the lower-image equation supplies a strict bound.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
variable {p : Peak A x K y} {u₀ : Peak X (x+d) L z}
local notation "ν" => push (f a) d

namespace Face
variable (v : Face p u₀ B Y f a)
include v

theorem back_old (q : Predecessor u₀.down f (x+d) i g) :
    Predecessor v.first.down (ν) (f x) i g := by
  obtain ⟨j,b,k,u,s⟩ := q
  have z := v.pat.lowered
  have u : u₀.down k j (μ x) := by rw [push_right v.pat.cut.le];exact u
  obtain ⟨r,t,o⟩ := Span.push_range v.pat.cut (lt u)
  obtain ⟨_,h,p',w⟩ := z.back (Nat.lt_succ_self _) t o u
  have e := (v.l.strict.monotone o.cap).trans_eq (commute_up v.lin v.l.strict d r)
  have c : Injects A B f :=
    ⟨fun {i} b => (v.l.strict.monotone (by rw [v.pat.left] at b;exact Nat.le_of_lt_succ b)).trans_lt
      v.first.bound,fun l _ => v.l.strict l,fun ⦃_ _ _⦄ e => v.l.carry (v.pat.left ▸ e)⟩
  refine ⟨_,b.trans e,_,(c.both_down p v.first rfl).apply p',?_⟩
  rw [← commute_map v.lin v.l.strict]
  exact s.trans ((Addr.strict v.l.strict).monotone w)

theorem back_right (b : v.last.down g i (f (x+d))) (l : f z ≤ i) :
    Predecessor v.first.down (ν) (f x) i g := by
  rcases v.r.after_peak u₀ v.last (v.lin.thin (v.pat.cut.trans_le (Nat.le_add_right _ _))) l b
    with q|q
  · exact v.back_old q
  have o := (v.last.down_same.loc (lt b)).mp (loc b)
  obtain ⟨e₁,e₂⟩ := v.pair.right v.r u₀ o q v.lin
  have eq := q.1.trans ((congrArg f e₁).trans (commute_up v.lin v.l.strict d y))
  rw [eq] at o
  obtain ⟨k,m,e⟩ := v.mid.round v.first.left o
  have u : k ≤ g := (e.iff_le v.mid.strict o.valid).mp (map_up v.mid.strict _)
  exact ⟨f y,eq.le,_,v.first.edge_iff.mpr ⟨m,u.trans_lt
    (q.2.2.trans_eq (congrArg (Addr.map f) e₂))⟩,e.cap⟩

theorem back_left (b : v.last.down g i (f (x+d))) (l : i < f z) :
    Predecessor v.first.down (ν) (f x) i g := by
  have w := (v.last.left_iff l).mp b
  rcases v.pat.pos with r|⟨r,q⟩
  · rcases lt_or_ge i (f a) with k|k
    · have e := (congrArg f r).trans (commute_up v.lin v.l.strict d y)
      rw [e] at w l
      have j : i < f y := v.mid.strict.lt_iff_lt.mp ((push_left k).trans_lt l)
      have t := (v.mid.early v.first.left k).mp w
      exact ⟨i,(push_left k).ge,g,(v.first.left_iff j).mpr t,
        (map_left (valid t) ((size t).trans k)).ge⟩
    obtain ⟨j,e,o⟩ := v.lin.thin (show a < z from v.r.strict.lt_iff_lt.mp (k.trans_lt l)) l
    obtain ⟨_,h,u,s⟩ := v.r.back (Nat.lt_succ_of_lt u₀.left) e o w
    exact v.back_old ⟨j,o.cap,h,(u₀.left_iff e).mpr u,s⟩
  have l' := l.trans_eq (congrArg f q)
  have t : B g i (f y) := by
    rw [r]
    exact (v.prior (Nat.lt_succ_self _)).mp (by rw [← q]; exact w)
  exact ⟨i,(push_left l').ge,g,(v.first.left_iff (l'.trans_eq (congrArg f r).symm)).mpr t,
    (map_left (valid t) ((size t).trans l')).ge⟩

theorem result : Slide v.first.down v.last.down (f a) d (f x+1) := by
  refine v.before.advance (v.l.strict v.pat.cut) (fun e => v.forward e) ?_
  intro g i b
  rw [v.width] at b
  rcases lt_or_ge i (f z) with l|l
  · exact v.back_left b l
  exact v.back_right b l

end Face

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Face.result
