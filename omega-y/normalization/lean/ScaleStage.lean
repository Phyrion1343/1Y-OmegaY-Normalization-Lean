import ScaleProvision

/-!
After a division the change of background starts at c, possibly earlier than the anchor a of the projection. Separate the two changes using an intermediate table.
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
variable {N M' : Addr}
def SupportAt (B X : Table) (c a d : Nat) :=
  c < a ∨ (a = c ∧ Secured B X (a+1) a d)

def SafeAt (B X : Table) (c x a d : ℕ) (K : Addr) (y : Nat) :=
  y = a → K.deg = 0 → X K a (a+d) → ¬ X K (a+d) (x+d) → K.q ≤ c → ¬Risk B (c+1) K

theorem SupportAt.same (h : SupportAt B X c a d) (k : Same F X (a+d+1)) :
    SupportAt B F c a d :=
  h.imp_right (fun v => ⟨v.1,v.2.same k⟩)

theorem SupportAt.le (h : SupportAt B X c a d) : c ≤ a := h.elim le_of_lt fun v => v.1.ge

theorem Within.after (h : Linear f c) (b : c < a) :
    Within X B f a d := by
  intro k i u v
  obtain ⟨j,e,r⟩ := h.thin b (lt v)
  exact (e.ne (r.unique u)).elim

theorem Scene.by_division {P : Scene n m} {p : Peak F x K y} (h : Slice p X D Y a d)
    (ord : Ordered F) (width : D.n = x+d+1) (hit : Touch X a (a+d))
    (v : ShiftCover X V c 1) (s : SupportAt P.S X c a d)
    (l : SafeAt P.S X c x a d K y) (top : Secured P.S V (c+1) c 1)
    (link : Touch V c (c+1)) (o : Proper P) (f : P.lhs = F) (t : P.rhs = V) (z : P.a = c) :
    P.A.rho ≤ P.B.rho := by
  subst F;subst V;subst c
  apply P.compare
  intro Q f w
  have u := w.window
  have g : P.m ≤ a+1 := Nat.succ_le_succ s.le
  have ax : a+1 ≤ X.n := by have := h.width;have := h.cut;omega
  obtain ⟨W,j,e⟩ := u.left.change (g.trans ax) (h.pre.restrict g)
  have earlier := j.same_tail u.left e h.pre g
  have m := u.lin.sub s.le
  rw [m.succ le_rfl] at earlier
  have gap : Within X Q.lhs f a d := by
    rcases s with b|⟨b,v⟩
    · exact .after u.lin b
    subst a;exact u.refs (o.secure v)
  have b : Q.lhs.rho ≤ W.rho := by
    refine h.lower_after ord width (u.left.later g (by rw [h.left];have := h.cut;omega))
      (j.later g ax) m earlier gap ?_ hit
    intro d' k z a'
    rcases lt_or_ge P.a K.q with r|r
    · exact u.safe (.inl r)
    exact u.safe (o.safe (valid p.bit) (pos p.bit) (l d' k z a' r))
  have e' := e
  unfold Scene.m at e'
  rw [u.lin.succ le_rfl] at e'
  apply b.trans
  apply Into.le
  refine ⟨_,v.after j u.right u.lin (u.same.trans e'.symm)
    ((P.rightS.trans P.leftS.symm).trans (h.pre.symm.restrict g)) ?_ link⟩
  intro k i o' b'
  exact u.refs (o.secure top) o' ((e' (Nat.lt_succ_self _)).mp b')

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.by_division
