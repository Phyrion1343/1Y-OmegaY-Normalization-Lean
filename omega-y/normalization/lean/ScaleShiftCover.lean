import ScaleApplyClone

/-!
Only the new anchor must be exact. Elsewhere a positive image suffices, including after an arbitrary permitted change of common prefix.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
local notation "ν" => push (f a) d

structure ShiftCover (A X : Table) (a d : Nat) : Prop where
  first : Slide A X a d (a+1)
  inc : Injects A X (push a d)

theorem ShiftCover.after (t : ShiftCover A X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1))
    (lin : Linear f a) (pre : Same Y B (f a+1))
    (old : Same X A (a+1)) (gap : Within X B f a d) (hit : Touch X a (a+d)) :
    Injects B Y (ν) := by
  have w : a+1+d ≤ X.n := by have := hit.bound;omega
  have h := Rebase.transport_slide t.first b c lin pre gap hit (Nat.lt_succ_self _) b.size w old
  refine ⟨?_,fun l _ => h.strict l,b.transport h.strict h.carries ?_⟩
  · intro i l
    rcases Nat.lt_or_ge i (f a) with r|r
    · rw [push_left r]
      exact r.trans (c.inside c.size)
    have r' := lin.back r
    have im := c.inside (t.inc.bound (b.below (r'.trans_lt l)))
    rwa [commute_up lin b.mono,r'] at im
  rw [lin.commute b.mono]
  exact (t.inc.comp c.injects).maps

theorem Slide.cover (s : Slide F T a 1 (x+1)) (l : a ≤ x)
    (w : F.n = x+1) (u : x+1 < T.n) : ShiftCover F T a 1 := by
  refine ⟨s.restrict (by omega),?_,fun l' _ => s.strict l',by rw [w];exact s.carries⟩
  intro i h
  unfold push;split <;> omega

theorem Slice.lower_move {p : Peak F x K y} (h : Slice p T D Y a 1)
    (b : Peak T (x+1) M i) (j : Joint A T D b a K y) :
    ShiftCover p.down b.down a 1 := by
  have l := h.cut
  rcases j with ⟨e,_⟩|⟨e,deg,_,w,m,_⟩
  · exact Slide.cover (by rw [e];exact h.floor) l.le p.down_n (by rw [b.down_n];omega)
  subst y
  obtain ⟨rfl,rfl⟩ := b.lost w m
  have s := (h.slide.source p.down_same).target b.down_same.symm
    (by intro j z; unfold push;split <;> omega)
  refine ⟨s.restrict l,?_,fun v' _ => s.strict v',?_⟩
  · intro j z
    rw [p.down_n] at z
    rw [b.down_n]
    unfold push;split <;> omega
  intro L j t width y'
  rw [p.down_n] at width
  rcases (Nat.le_of_lt_succ width).eq_or_lt with e|z'
  case inr => exact s.carry z' y'
  subst t
  rw [push_right l.le]
  rcases Nat.lt_or_ge j a with z|z
  · rw [push_left z,map_left (valid y') ((size y').trans z),
      b.left_iff (by omega),h.clone_earlier z]
    exact (h.pre (Nat.lt_succ_self _)).mpr ((p.left_iff z).mp y')
  apply b.persist (h.image z y')
  have k := Addr.old_below (d:=1) (valid p.bit) (valid y') p.root_le (Table.pos p.bit)
    ((p.right_iff z).mp y').2
  rcases Addr.lip_cases (h:=K) (a:=a) with q|⟨_,_,q,_⟩
  · exact fun e => (k.trans_eq q).ne e.2
  rw [q,Addr.deg_tip] at deg;omega

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.ShiftCover.after
#print axioms OmegaY.Normalization.Scale.Table.Slice.lower_move
