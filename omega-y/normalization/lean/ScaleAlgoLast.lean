import ScaleAlgoDuplicate

/-!
Computing the corrected terminal column of a division. At a protected zero degree the required peak itself is restored.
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
def adjust (M T : Mat) (n a x : ℕ) : Col :=
  let K := top (M x)
  let y := peak (M x) x
  let V := copy T a 1 x (lowerCol M x (M x))
  if y = a ∧ K.deg = 0 ∧ (K,a) ∈ T (a+1) ∧ reaches M n (x+1) K.q K then
    lead T (a+1) K V
  else up T (x+1) V

theorem adjust_ok {b : Peak X (x+1) h i} {b' : Peak F x K y}
    (u : Shows A M A.n) (r : Shows F M (x+1)) (v : Shows X O (x+1))
    (s : Slice b' X D Y a 1) (q : Joint A X D b a K y) :
    Reads X (x+1) (adjust M O A.n a x) := by
  let C := copy O a 1 x (lowerCol M x (M x))
  have j := r (Nat.lt_succ_self _)
  have l := s.cut
  have e := v (Nat.succ_lt_succ l)
  have w : Reads D (x+1) C := copy_eq s.floor (v.change s.start le_rfl le_rfl) l
    (down_column b' (r.restrict (Nat.le_succ _)) j)
  unfold adjust
  dsimp only
  rw [top_eq j b',peak_eq j b']
  split
  · next z =>
    obtain ⟨rfl,d,t,f⟩ := z
    have g := s.finish q
    have y' : Risk A (x+1) K := (reaches_iff u).mp f
    have eq := (g.special rfl d (e.mp t)).1
    have a' : i = y+1 := by
      rcases g.shape with ⟨p,_⟩|⟨_,p,_⟩
      · rwa [push_at] at p
      exact (g.early rfl p d y').elim
    subst i h
    apply lead_column b v
    intro g i p
    exact w.mem.trans (s.right (by rw [push_at];exact p))
  next z =>
    have eq : b.down = D := by
      rcases q with q|⟨y',d,t,_,_,f,_⟩
      · exact q.1
      exact (z ⟨y',d,e.mpr t,(reaches_iff u).mpr f⟩).elim
    exact up_column b s.ordered v (eq.symm ▸ w)

theorem split_col (u : Shows A M A.n) (s : Division A B a H x) :
    Reads B (x+1) (adjust M (duplicate M a H x) A.n a x) := by
  obtain ⟨Y,T,D,_,_,_,_,p,b,e,_,v,_,q⟩ := s.data
  subst T
  have z := duplicate_ok u s s.left le_rfl
  have w := adjust_ok u (u.change (take_same A (x+1)) s.size le_rfl)
    (z.change (take_same B (x+1+1)) le_rfl (Nat.le_succ _)) v q
  exact w.change (take_same _ _).symm (Nat.lt_succ_self _)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.adjust_ok
#print axioms OmegaY.Normalization.Scale.Machine.split_col
