import Stages

/-! # Protected last children after a split to the left -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {d e x y K r a n j t : Nat} {X B Y U : Table} {f : Stretch}

namespace Scene
variable {P Q : Scene d e}

/-- Recover an original suffix reference from any suffix reference
to the image of the anchor. -/
theorem Mapped.tracks (h : Mapped P Q f) (s : Rebase P.S Q.S f P.m)
    (thin : f.Thin P.a) : Tracks P Q f := by
  refine ⟨?_,fun e l => False.elim (Nat.ne_of_lt (thin l) e),
    fun e l => False.elim (Nat.ne_of_lt (thin l) e)⟩
  rintro k q ⟨z,v⟩
  have u := lt v
  rw [← h.at_a] at u v
  have w := h.linear.back (Nat.le_of_lt u)
  have m : P.m ≤ f.dn z := by unfold m;rw [w.2];omega
  have b : Q.S k q (f P.a) (f (f.dn z)) := by rwa [w.1]
  have c := ((s.rel m).mp b).2
  rw [f.project] at c
  exact ⟨_,c⟩

theorem rebase (P : Scene d e) (b : Rebase P.A B f P.m)
    (c : Rebase P.B U f P.m) (lin : f.Linear P.a) (pre : Same U B (f P.a+1)) :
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

/-- A common suffix bounded by the old connection can be attached
before performing a split at any earlier position. In particular this
handles the extra child used by the shortest-period strategy. -/
theorem spacer {p : Peak P.lhs x K r y} (c : Covered p P.rhs P.a n) (pos : 0 < n)
    (top : ∀ {k q}, Used P k q → P.rhs k q P.a (P.a+n))
    (b : Rebase P.A B f P.m) (u : Rebase P.B U f P.m)
    (lin : f.Linear P.a) (pre : Same U B (f P.a+1)) (thin : f.Thin P.a) :
    B.rho ≤ U.rho := by
  obtain ⟨Q,rfl,rfl,h,s⟩ := P.rebase b u lin pre
  apply Q.compare
  intro R g w
  have z := h.comp w.maps
  have t := Tracks.comp h w.maps (h.tracks s thin) w.tracks
  have l : Same R.rhs R.lhs ((g.comp f).up P.a+1) := by
    rw [z.at_a];exact R.rightS.trans R.leftS.symm
  refine c.after z.left z.right z.linear l (P.rightS.trans P.leftS.symm) ?_ pos
  intro k q i a' j' v
  exact top (t.gap a' j' ((R.leftS (by rw [z.at_a];exact Nat.lt_succ_self _)).mp v))

/-- First compare with a copy through the last child, then send
that copy into the retained branch, including the child itself. -/
theorem via_spacer {I : Scene j t} {p : Peak I.lhs x K r y}
    (c : Covered p I.rhs I.a n) (pos : 0 < n)
    (top : ∀ {k q}, Used I k q → I.rhs k q I.a (I.a+n))
    (l : P.a < I.a) (w : I.A = P.lhs) (g : Stage P I.B) :
    P.A.rho ≤ P.B.rho := by
  have v : Same I.B P.lhs (I.a+1) := by rw [← w];exact I.right.pair I.left
  have t : I.a < P.lhs.n := by rw [← w,I.left.width];have a' := I.size;unfold m at a';omega
  have y' : I.a < I.B.n := by rw [I.right.width];have a' := I.size;unfold m at a';omega
  refine via (n:=n) g (.inl l) v t y' ?_
  intro B U Y f z b u lin s _
  rw [← w] at b
  exact spacer c pos top b u lin s (z.lin.thin l)

end Scene

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Scene.via_spacer
