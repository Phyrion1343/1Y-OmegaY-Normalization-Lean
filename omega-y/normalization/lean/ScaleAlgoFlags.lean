import ScaleAlgoGate

/-!
All boundary tests use the last column or the exact last column of its predecessor and copied predecessor.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
namespace Panel
variable (f' : Panel)

abbrev front (M : Mat) := project M f'.s.a f'.s.d f'.s.x
abbrev old (M : Mat) := lowerCol M f'.s.tip (M f'.s.tip)
abbrev predictedDown (M : Mat) :=
  copy M f'.s.a f'.s.d f'.s.x (lowerCol M f'.s.x (f'.front M))

abbrev low (M : Mat) := f'.y = f'.s.a ∧ f'.k.deg = 0 ∧ (f'.k,f'.s.a) ∈ M f'.s.base
abbrev more (M : Mat) (n : Nat) := f'.s.tip+1 < n ∧ linked (M (f'.s.tip+1)) f'.b
abbrev seam (M : Mat) := ¬agree (f'.old M) (f'.predictedDown M) f'.s.tip
abbrev cut (M : Mat) := f'.low M ∧ (f'.k,f'.s.base) ∉ M f'.s.tip
abbrev cap (M : Mat) :=
  f'.low M ∧ f'.seam M ∧ (f'.k,f'.s.base) ∈ M f'.s.tip ∧
    (f'.k,f'.s.base) ∉ f'.old M

abbrev keep (M : Mat) (n : Nat) :=
  f'.more M n ∨ f'.seam M ∧ ¬(f'.cap M ∧ reaches M n (f'.s.tip+1) f'.k.q f'.k)
abbrev extra (M : Mat) (n : Nat) :=
  f'.cut M ∨ f'.cap M ∧ f'.keep M n ∧ ¬f'.more M n ∧
    ¬reaches M n (f'.s.tip+1) f'.s.a (f'.s.h.lip f'.s.a)

def start (M : Mat) (n : Nat) := if f'.keep M n then f'.b else f'.s.tip+1

end Panel

theorem old_col (u : Shows A M A.n) (p : Plan w) :
    Reads p.old.down w.last ((view p).old M) := by
  have z := shows_old u w
  exact down_column p.old (z.restrict (Nat.le_succ _)) (z (Nat.lt_succ_self _))

theorem predicted_col (u : Shows A M A.n) (p : Plan w) :
    Reads p.D w.last ((view p).predictedDown M) :=
  copy_eq p.slice.floor ((shows_old u w).change p.slice.start (Nat.le_succ _) le_rfl) w.cut
    (down_column p.top (shows_front u p) (projected_col u p))

theorem low_iff (u : Shows A M A.n) (p : Plan w) : (view p).low M ↔ p.Low :=
  and_congr_right fun _ => and_congr_right fun _ =>
    (shows_old u w (Nat.lt_succ_of_lt w.axis)).mem

theorem more_iff (u : Shows A M A.n) (p : Plan w) : (view p).more M A.n ↔ p.More :=
  ⟨fun e => (linked_iff (u e.1)).mp e.2,fun e => ⟨e.bound,(linked_iff (u e.bound)).mpr e⟩⟩

theorem seam_iff (u : Shows A M A.n) (p : Plan w) : (view p).seam M ↔ p.Seam := by
  unfold Panel.seam Plan.Seam
  rw [agree_iff (old_col u p) (predicted_col u p)]
  apply not_congr
  exact ⟨fun e => (p.old.down_same.trans p.slice.start.symm).forced p.old.down_n p.width e,
    fun e => by rw [e]; exact Agree.refl _ _⟩

theorem cut_iff (u : Shows A M A.n) (p : Plan w) : (view p).cut M ↔ p.Cut :=
  and_congr (low_iff u p) (not_congr (shows_old u w (Nat.lt_succ_self _)).mem)

theorem cap_iff (u : Shows A M A.n) (p : Plan w) : (view p).cap M ↔ p.Cap :=
  and_congr (low_iff u p) (and_congr (seam_iff u p)
    (and_congr (shows_old u w (Nat.lt_succ_self _)).mem (not_congr (old_col u p).mem)))

theorem keep_iff (u : Shows A M A.n) (p : Plan w) : (view p).keep M A.n ↔ p.Keep :=
  or_congr (more_iff u p) (and_congr (seam_iff u p)
    (not_congr (and_congr (cap_iff u p) (reaches_iff u))))

theorem extra_iff (u : Shows A M A.n) (p : Plan w) : (view p).extra M A.n ↔ p.Extra :=
  or_congr (cut_iff u p) (and_congr (cap_iff u p) (and_congr (keep_iff u p)
    (and_congr (not_congr (more_iff u p)) (not_congr (reaches_iff u)))))

theorem start_eq (u : Shows A M A.n) (p : Plan w) :
    (view p).start M A.n = p.cutAt := by
  unfold Panel.start Plan.cutAt
  by_cases v : p.Keep
  · rw [if_pos v,if_pos ((keep_iff u p).mpr v)];rfl
  rw [if_neg v,if_neg (mt (keep_iff u p).mp v)];rfl

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.extra_iff
#print axioms OmegaY.Normalization.Scale.Machine.start_eq
