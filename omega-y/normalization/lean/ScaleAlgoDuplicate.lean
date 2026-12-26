import ScaleAlgoSheet

/-!
Building the block of a split from left to right. The clone preserves the full past, then every copy uses the prefix just constructed.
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
def withRoot (M : Mat) (a : Nat) (H : Addr) : Mat :=
  setAt M (a+1) (M a ++ through (M a) a H)

def duplicate (M : Mat) (a : Nat) (H : Addr) : Nat → Mat
  | 0 => withRoot M a H
  | j+1 =>
    let U := duplicate M a H j
    if j ≤ a then U else setAt U (j+1) (copy U a 1 j (M j))

theorem root_ok (u : Shows A M A.n) (v : Division A B a H x) :
    Shows B (withRoot M a H) (a+1+1) := by
  have l := v.left.trans v.size
  have z := u.change v.same l le_rfl
  apply z.add
  intro g i
  have t := z (Nat.lt_succ_self a)
  rw [List.mem_append,t.mem,through_iff t (loc v.link)]
  rcases lt_trichotomy i a with r|rfl|r
  · simp only [r.ne',false_and,or_false,v.earlier r]
  · exact ⟨by rintro (q|⟨_,b,d⟩)
              · exact ((lt_irrefl _) (lt q)).elim
              exact lower v.link b d,
      fun e => .inr ⟨rfl,loc e,v.cap e⟩⟩
  exact iff_of_false (by rintro (b|⟨e,_⟩)
                         · exact (r.asymm (lt b))
                         exact r.ne e)
    (fun e => r.not_ge (Nat.le_of_lt_succ (lt e)))

theorem duplicate_init (l : j ≤ a+1) :
    duplicate M a H j = withRoot M a H := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [duplicate,if_pos (by omega : j ≤ a),ih (by omega)]

theorem duplicate_ok (u : Shows A M A.n) (v : Division A B a H x)
    (l : a < j) (e : j ≤ x) :
    Shows B (duplicate M a H j) (j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|r
    · rw [duplicate_init le_rfl];exact root_ok u v
    have t := ih r (by omega)
    rw [duplicate,if_neg r.not_ge]
    exact t.add (copy_eq (v.slide.restrict e) t r (u ((show j < x from e).trans v.size)))

end Machine

end OmegaY.Normalization.Scale
