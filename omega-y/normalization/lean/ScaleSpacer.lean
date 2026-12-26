import ScalePickBounds

/-!
Comparing both prefixes with one extra child. A second, earlier cut moves this entire comparison while leaving its anchor a singleton.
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
def Unrestricted (A X : Table) (a d : ℕ) :=
  ∀ ⦃B W : Table⦄ ⦃f : ℕ → ℕ⦄, Rebase A B f (a+1) → Rebase X W f (a+1) →
    Linear f a → Same W B (f a+1) → Within X B f a d → B.rho ≤ W.rho

theorem Slice.unrestricted {p : Peak A x K y} (t : Slice p X D Y a d)
    (o : Ordered A) (w : D.n = x+d+1) (hit : Touch X a (a+d))
    (no : y = a → K.deg = 0 → X K a (a+d) → X K (a+d) (x+d)) :
    Unrestricted A X a d :=
  fun ⦃_ _ _⦄ b c l e g => t.lower_after o w b c l e g
    (fun r v h z => (z (no r v h)).elim) hit

namespace Scene
variable {P Q : Scene d e}

theorem Mapped.tracks (h : Mapped P Q f) (s : Rebase P.S Q.S f P.m)
    (thin : Single f P.a) : Tracks P Q f := by
  constructor
  · rintro k ⟨z,v⟩
    rw [← h.at_a] at v
    have u := lt v
    have w := h.linear.back u.le
    rw [← w] at v u
    obtain ⟨_,g,e,m⟩ := s.packed.back (s.below (bound v)) (s.mono.lt_iff_lt.mp u)
      (Group.last s.mono _) v
    exact ⟨g,⟨_,e⟩,m⟩
  intro k i l b
  obtain ⟨j,w,e⟩ := thin (lt b)
  exact (w.ne (e.unique l)).elim

theorem rebase (P : Scene d e) (b : Rebase P.A B f P.m)
    (c : Rebase P.B U f P.m) (lin : Linear f P.a) (pre : Same U B (f P.a+1)) :
    ∃ Q : Scene d e, Q.A = B ∧ Q.B = U ∧ Mapped P Q f ∧ Rebase P.S Q.S f P.m := by
  have eq : f P.m = f P.a+1 := lin.succ (Nat.le_refl _)
  rw [← eq] at pre
  obtain ⟨T,s,v⟩ := b.change P.size P.left.same.symm
  have p := P.left.rebased s b v.symm
  have q := P.right.rebased s c (pre.trans v.symm)
  have u := b.keep_cut d P.wideL
  have w := c.keep_cut e P.wideR
  rw [lin.succ (Nat.le_refl _)] at p q
  rw [eq] at u w
  exact ⟨⟨T,B,U,f P.a,p,q⟩,rfl,rfl,⟨rfl,lin,u,w⟩,s⟩

theorem spacer (c : Unrestricted P.lhs P.rhs P.a n)
    (top : ∀ {k}, Used P k → P.rhs k P.a (P.a+n))
    (b : Rebase P.A B f P.m) (u : Rebase P.B U f P.m)
    (lin : Linear f P.a) (pre : Same U B (f P.a+1)) (thin : Single f P.a) :
    B.rho ≤ U.rho := by
  obtain ⟨Q,rfl,rfl,h,s⟩ := P.rebase b u lin pre
  apply Q.compare
  intro R g w
  have z := h.comp w.maps
  have t := Tracks.comp h w.maps (h.tracks s thin) w.tracks
  have l : Same R.rhs R.lhs ((g ∘ f) P.a+1) := by
    rw [z.at_a];exact R.rightS.trans R.leftS.symm
  refine c z.left z.right z.linear l ?_
  intro k i a' v
  obtain ⟨q,g',m⟩ := t.gap a' ((R.leftS (by rw [z.at_a];exact Nat.lt_succ_self _)).mp v)
  exact ⟨q,top g',m.le⟩

theorem via_spacer {I : Scene j t} (c : Unrestricted I.lhs I.rhs I.a n)
    (top : ∀ {k}, Used I k → I.rhs k I.a (I.a+n))
    (l : P.a < I.a) (eq : I.A = P.lhs)
    (v : ShiftCover I.B P.rhs P.a 1) (h : Touch P.rhs P.a (P.a+1))
    (sup : Supports P P.rhs 1) : P.A.rho ≤ P.B.rho := by
  have y : Same I.B P.lhs I.m := by rw [← eq];exact I.right.pair I.left
  have g : P.m ≤ I.m := Nat.succ_le_succ l.le
  have w : I.m ≤ I.B.n := (Nat.le_add_right _ _).trans I.wideR
  have w' : I.m ≤ P.lhs.n := by rw [← eq];exact (Nat.le_add_right _ _).trans I.wideL
  apply P.compare
  intro R f u
  have z := u.window
  obtain ⟨T,r,s⟩ := z.left.change (g.trans w) (y.restrict g)
  have li := z.lin.sub l.le
  have a := r.same_tail z.left s y g
  unfold Scene.m at a s
  rw [li.succ le_rfl] at a
  rw [z.lin.succ le_rfl] at s
  have b := z.left.later g w'
  rw [← eq] at b
  refine (spacer c top b (r.later g w) li a (z.lin.thin l)).trans ?_
  apply Into.le
  refine ⟨_,v.after r z.right z.lin (z.same.trans s.symm)
    ((P.rightS.trans P.leftS.symm).trans (y.symm.restrict g)) ?_ h⟩
  intro k i o e
  exact z.refs sup o ((s (Nat.lt_succ_self _)).mp e)

end Scene

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.via_spacer
