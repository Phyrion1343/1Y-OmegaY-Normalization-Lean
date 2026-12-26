import ScalePlainDone

/-!
The last-column correction for a clone. Stop at the exact seam or at the last saturated representative demanded by the suffix.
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
theorem Filled.one (T : Table) (a : Nat) : Filled T a 1 := by
  intro k i h z
  have := lt z
  obtain rfl : i = a := by omega
  exact ⟨k,z,map_up (pushMono _ _) _⟩

def Joint (A X D : Table) (b : Peak X (x+1) L i) (a : Nat) (K : Addr) (y : Nat) :=
  (b.down = D ∧ (y = a → K.deg = 0 → X K a (a+1) → ¬ X K (a+1) (x+1) →
    ¬ Risk A (x+1) K)) ∨
  (y = a ∧ K.deg = 0 ∧ X K a (a+1) ∧ X K (a+1) (x+1) ∧ ¬ b.down K (a+1) (x+1) ∧
    Risk A (x+1) K ∧ b.down ≠ D)

theorem Slice.tight {p : Peak F x K y} (t : Slice p X D Y a 1)
    (o : Ordered F) (dw : D.n = x+1+1) (A : Table)
    (u : y = a → K.deg = 0 → X K a (a+1) → Risk A (x+1) K → X K (a+1) (x+1)) :
    ∃ T L i, ∃ b : Peak T (x+1) L i, Slice p T D Y a 1 ∧
      Joint A T D b a K y := by
  induction X using (InvImage.wf Table.rho Ordinal.lt_wf).induction with
  | h X ih =>
    rcases split_last X (x+1) with w|⟨k,i,b⟩
    · obtain ⟨_,l⟩ := Short.diff t.above
      obtain ⟨_,v,_⟩ := l.bit
      exact (w v).elim
    rcases t.step_or_equal b o dw with e|e
    · exact ⟨X,k,i,b,t,.inl ⟨e,fun g d l m v => m (u g d l v)⟩⟩
    by_cases f : y = a ∧ K.deg = 0 ∧ X K a (a+1) ∧ Risk A (x+1) K ∧
      ¬b.down K (a+1) (x+1)
    · obtain ⟨r,k',l,v,m⟩ := f
      refine ⟨X,k,i,b,t,.inr ⟨r,k',l,u r k' l v,m,v,?_⟩⟩
      intro z
      have g := e.above
      rw [z] at g
      exact g.2 (Agree.refl _ _)
    exact ih b.down (desc_lt (b.desc t.width)) e
      (fun g d l v => Classical.byContradiction fun z =>
        f ⟨g,d,(b.down_same (Nat.succ_lt_succ t.cut)).mp l,v,z⟩)

theorem Clone.start_slice (p : Peak F x K y) (o : Ordered F) (w : F.n = x+1)
    (l : a < x) (c : Clone F Y a J) :
    ∃ D, D.n = x+1+1 ∧ Slice p Y D Y a 1 := by
  have m : Slide F Y a 1 (x+1) := by rw [← w]; exact c.moved.packed
  obtain ⟨D,u⟩ := move_last ((m.restrict (Nat.le_succ _)).source p.down_same) l
  have n := c.width.trans (by rw [w])
  exact ⟨D,u.width,w,n,l,by decide,c.same,u.slide,m,u.pre,Same.refl _ _,
    u.monotone ⟨.refl _ _,m,n,fun _ z => z⟩ l p.lt_down,.refl _ _,c.ordered o,.one _ _⟩

theorem Slice.clone_hit {p : Peak F x K y} (t : Slice p Y D Y a 1)
    (e : y = a) (h : Y K a (a+1)) : Y K (a+1) (x+1) := by
  subst y
  have v := t.ceil.carry (Nat.lt_succ_self _) p.bit
  rw [push_at,push_right t.cut.le] at v
  exact Table.lower v (dest h) (map_up t.ceil.strict _)

theorem Clone.adjust (p : Peak F x K y) (o : Ordered F) (w : F.n = x+1)
    (l : a < x) (c : Clone F Y a J) (A : Table) :
    ∃ T D L i, ∃ b : Peak T (x+1) L i, Slice p T D Y a 1 ∧ Joint A T D b a K y := by
  obtain ⟨D,d,t⟩ := c.start_slice p o w l
  obtain ⟨T,k,i,b,h,e⟩ := t.tight o d A (fun e _ v _ => t.clone_hit e v)
  exact ⟨T,D,k,i,b,h,e⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Clone.adjust
