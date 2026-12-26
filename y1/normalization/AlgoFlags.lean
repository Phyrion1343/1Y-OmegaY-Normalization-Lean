import AlgoReach

/-! # Testing the low return, the old seam and continuation of the branch -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}

abbrev Site.tip (s : Site) := s.x + s.d
abbrev Site.base (s : Site) := s.a + s.d

structure Frame where
  s : Site
  y : Nat
  k : Label
  b : Nat

def frame (M : Mat) (s : Site) : Frame :=
  let C := project M s.a s.d s.x
  ⟨s,peak C s.x,top C s.x,child M s.tip s.a⟩

def view (p : Plan w) : Frame := ⟨here w,p.y,key p.K p.r,p.b⟩

theorem frame_eq (u : Shows A M A.n) (p : Plan w) : frame M (here w) = view p := by
  have c := projected_col u p
  change Frame.mk (here w) (peak (project M w.a w.d w.x) w.x) (top (project M w.a w.d w.x) w.x) (child M w.last w.a) = _
  rw [c.peak_eq p.top,c.top_eq p.top,projected_child u p]
  rfl

namespace Frame
variable (f : Frame)

abbrev front (M : Mat) := project M f.s.a f.s.d f.s.x
abbrev low := f.y = f.s.a ∧ f.k < f.s.h
abbrev more (M : Mat) (n : Nat) := f.s.tip+1 < n ∧ M (f.s.tip+1) f.b ≠ ⊥
abbrev retained (M : Mat) := seam M f.s.a f.s.d f.s.x (f.front M)
abbrev cut (M : Mat) := f.low ∧ M f.s.tip f.s.base < f.k
abbrev cap (M : Mat) :=
  f.low ∧ f.retained M ∧ f.k ≤ M f.s.tip f.s.base ∧
    lower M f.s.tip (M f.s.tip) f.s.base < f.k

end Frame

theorem low_iff (p : Plan w) : (view p).low ↔ p.Low := by
  apply and_congr_right
  intro b
  change p.y = w.a at b
  change key p.K p.r < key w.H w.g ↔ w.X p.K p.r w.a w.anchor
  rw [key_lt]
  constructor
  · intro e
    have z := (at_row p.top.bit).change p.same.symm p.top.left
    rw [b] at z
    have y := z.change w.start (Nat.lt_succ_of_lt (Nat.lt_trans w.cut w.current))
    exact (w.start (Nat.lt_succ_of_lt w.axis)).mp (w.predecessor y e)
  exact fun h => w.anchor_bound ((w.start (Nat.lt_succ_of_lt w.axis)).mpr h)

theorem more_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).more M A.n ↔ p.More := by
  change (w.last+1 < A.n ∧ M (w.last+1) p.b ≠ ⊥) ↔ Touch A p.b (w.last+1)
  exact ⟨fun e => (u e.1 (Nat.lt_succ_of_lt p.path.lt)).yes.mp e.2,
    fun e => ⟨e.bound,(u e.bound e.lt).yes.mpr e⟩⟩

theorem direct_at (u : Shows A M A.n) (v : p.Low) :
    key p.K p.r ≤ M w.last w.anchor ↔ w.X p.K p.r w.anchor w.last := by
  have z := (shows_old u w) (Nat.lt_succ_self _) w.axis
  rw [z.bit]
  exact (and_iff_right (show RowAt w.X w.anchor p.K p.r from .inr (Table.root v.2))).symm

theorem direct_old (u : Shows A M A.n) (v : p.Low) :
    key p.K p.r ≤ lower M w.last (M w.last) w.anchor ↔
      p.old.down p.K p.r w.anchor w.last := by
  have y := shows_old u w
  have z := lower_column (y.trim (Nat.le_succ _)) (y (Nat.lt_succ_self _)) p.old w.axis
  have f : RowAt w.X w.anchor p.K p.r := .inr (Table.root v.2)
  rw [z.bit]
  exact (and_iff_right (f.change p.old.down_same w.axis)).symm

theorem cut_iff (u : Shows A M A.n) (p : Plan w) : (view p).cut M ↔ p.Cut := by
  simp only [Frame.cut,low_iff]
  apply and_congr_right
  intro z
  exact (not_le (a:=key p.K p.r) (b:=M w.last w.anchor)).symm.trans (not_congr (direct_at u z))

theorem cap_iff (u : Shows A M A.n) (p : Plan w) : (view p).cap M ↔ p.Cap := by
  simp only [Frame.cap,low_iff]
  apply and_congr_right
  intro z
  refine and_congr (projected_seam u p) (and_congr (direct_at u z) ?_)
  exact (not_le (a:=key p.K p.r) (b:=lower M w.last (M w.last) w.anchor)).symm.trans
    (not_congr (direct_old u z))

end OneY.Normalization.Machine
