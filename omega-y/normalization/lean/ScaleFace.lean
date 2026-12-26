import ScaleExtra

/-!
First inclusion for the square of two lowered columns. All old rows transfer by composition. An extra row can occur only at the highest endpoint.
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

structure Face (p : Peak A x K y) (u₀ : Peak X (x+d) L z) (B Y : Table) (f : ℕ → ℕ) (a : ℕ) : Prop where
  pat : Pattern p u₀ a
  lin : Linear f a
  l : Span A B f (x+1)
  r : Span X Y f (x+d+1)
  first : Peak B (f x) (K.map f) (f y)
  last : Peak Y (f (x+d)) (L.map f) (f z)
  prior : Same Y B (f a+1)
  mid : Slide B Y (f a) d (f x)
  pair : PairRows B Y f a d K y L z

namespace Face
variable (v : Face p u₀ B Y f a)
include v
theorem width : ν (f x) = f (x+d) :=
  ((commute_up v.lin v.l.strict d x).symm.trans (congrArg f (push_right v.pat.cut.le)))
theorem before : Slide v.first.down v.last.down (f a) d (f x) :=
  (v.mid.source v.first.down_same).target v.last.down_same.symm
    (fun _ s => (v.mid.strict s).trans_eq v.width)
theorem source : Span A B f x := v.l.restrict (Nat.le_succ _)

theorem old (_l : i < x) (b : p.down g i x) :
    v.last.down ((g.map f).map (ν)) (ν (f i)) (f (x+d)) := by
  have z := v.pat.lowered.carry (Nat.lt_succ_self _) b
  rw [push_right v.pat.cut.le] at z
  have w : Injects X Y f :=
    ⟨fun {i} t => (v.r.strict.monotone (by rw [v.pat.right] at t;exact Nat.le_of_lt_succ t)).trans_lt
      v.last.bound,fun l _ => v.r.strict l,fun ⦃_ _ _⦄ e => v.r.carry (v.pat.right ▸ e)⟩
  have t := (w.both_down u₀ v.last rfl).apply z
  rw [commute_up v.lin v.l.strict d i,commute_map v.lin v.l.strict] at t
  exact t

theorem forward_left (l : i < f y) (b : v.first.down g i (f x)) :
    v.last.down (g.map (ν)) (ν i) (f (x+d)) := by
  have t := (v.first.left_iff l).mp b
  rcases v.pat.pos with r|⟨r,o⟩
  · have w := (congrArg f r).trans (commute_up v.lin v.l.strict d y)
    apply (v.last.left_iff ((v.mid.strict l).trans_eq w.symm)).mpr
    rw [w]
    exact v.mid.carry v.first.left t
  have b' := l.trans_eq (congrArg f r)
  have m : ν i = i := push_left b'
  apply (v.last.left_iff (m.trans_lt (b'.trans_eq (congrArg f o).symm))).mpr
  rw [map_left (valid t) ((size t).trans b'),m,congrArg f o]
  exact (v.prior (Nat.lt_succ_self _)).mpr (by rw [congrArg f r] at t;exact t)

theorem forward (b : v.first.down g i (f x)) :
    v.last.down (g.map (ν)) (ν i) (ν (f x)) := by
  rw [v.width]
  rcases lt_or_ge i (f y) with m|m
  · exact v.forward_left m b
  rcases v.l.after_peak p v.first (v.lin.thin v.pat.cut) m b with ⟨j,q,h,t,w⟩|w
  · have k : j < x := lt t
    have c := Foot.stem ((v.first.right_iff m).mp b).1
      (v.l.carry (Nat.lt_succ_self _) ((p.right_iff
        (v.l.strict.le_iff_le.mp (m.trans q))).mp t).1) q w
    have t' := v.mid.carries.foot v.mid.strict (v.l.strict k) c
    have n := (v.mid.strict (v.l.strict k)).trans_eq v.width
    exact ((Foot.same v.last.down_same n).mpr t').depart (v.old k t)
      ((Addr.strict v.mid.strict).monotone w)
  obtain ⟨eq,l⟩ := v.pair.left v.l p ((v.first.down_same.loc (lt b)).mp (loc b)) w v.lin
  have z' := (congrArg f eq).trans (commute_up v.lin v.l.strict d y)
  have q : ν i = f z := by rw [w.1,z']
  have t := v.mid.loc_map (lt b) ((v.first.down_same.loc (lt b)).mp (loc b))
  rw [q] at t ⊢
  exact v.last.edge_iff.mpr ⟨t,l⟩
end Face

end Table

end OmegaY.Normalization.Scale
