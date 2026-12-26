import Projection

/-! # Whole virtual repetitions in a suffix comparison -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A T B X Y Z : Table} {r K a n x d e D : Nat} {f : Stretch}

theorem Virtual.more {p : Peak A x K r a} (v : Virtual p T)
    (h : Slide T B ((Stretch.shift a (x-a)).up a)
      (n*((Stretch.shift a (x-a)).up x-(Stretch.shift a (x-a)).up a))
      ((Stretch.shift a (x-a)).up x+1)) :
    Slide A B a ((n+1)*(x-a)) (x+1) := by
  let f := Stretch.shift a (x-a)
  have z := Packed.comp v.packed h (by
    intro j t; exact Nat.lt_succ_of_le (f.mono (Nat.le_of_lt_succ t)))
  rw [v.length] at z
  have c : (Stretch.shift (f a) (n*(x-a))).comp f = Stretch.shift a ((n+1)*(x-a)) := by
    change (Stretch.shift (push a (x-a) a) (n*(x-a))).comp _ = _
    rw [push_base,Stretch.shift_add,Nat.succ_mul,Nat.add_comm (x-a)]
  rwa [c] at z

/-- The prefix of the n-th expansion with its seam, followed by one
whole shifted block retaining the active last column. -/
theorem Peak.repeat_exists (p : Peak A x K r a) (w : A.n = x+1) (n : Nat) :
    ∃ V, Tiles p.down V a x n ∧ V.n = border x a (n+1)+1 ∧
      Slide A V a ((n+1)*(x-a)) (x+1) ∧ V.rho = A.rho := by
  induction n generalizing A x r a with
  | zero =>
    obtain ⟨V,v⟩ := p.virtual_exists
    refine ⟨V,⟨v.start,?_⟩,?_,?_,v.equal w⟩
    · intro b l
      exact Packed.same ((Tiles.initial p.down a x).block b l) v.start.symm
        (by intro j s; change push a (b*(x-a)) j < _; rw [Nat.eq_zero_of_le_zero l];simpa using s)
    · simpa [border] using v.width
    · simpa using v.packed
  | succ n ih =>
    obtain ⟨T,v⟩ := p.virtual_exists
    obtain ⟨V,t,l,h,e⟩ := ih v.peak v.last
    rw [v.border_eq] at l
    exact ⟨V,v.shift t,l,v.more h,e.trans (v.equal w)⟩

theorem Scene.repetition {P : Scene d e} (p : Peak P.lhs x K r P.a)
    (left : P.lhs.n = x+1) (wide : P.rhs.n = P.lhs.n+D)
    (t : Tiles p.down Z P.a x n) (s : Same P.rhs Z (P.a+D+1))
    (eq : P.a+D = border x P.a n) (top : P.Supports P.rhs D)
    (body : Slide P.lhs P.rhs P.a D P.lhs.n) :
    P.B.rho = P.A.rho := by
  have ax := p.left
  have bx := border_ge x P.a n
  have dp : 0 < D := by omega
  apply compare_eq
  intro f B Y w
  obtain ⟨b,wid⟩ := w.full top dp wide body
  have l : f P.a < B.n := w.left.inside (by rw [left];omega)
  apply le_antisymm
  · have end' := w.left.end_eq ax left
    have p' := w.left.peak ax p
    obtain ⟨V,v,z,h,rank⟩ := p'.repeat_exists end' n
    have sm : Same Y V (f (P.a+1)) := by
      rw [w.lin.succ (Nat.le_refl _)]
      exact w.same.trans ((v.start.restrict (Nat.succ_le_succ (Nat.le_of_lt p'.left))).trans
        (p'.down_same.restrict p'.left)).symm
    have g := tiles_anchor p p' t v w.left.injects
      (by rw [z];exact Nat.lt_succ_of_lt (border_strict p'.left (Nat.lt_succ_self _)))
      w.right w.lin (by rw [wide,left];omega) eq s (fun _ _ => rfl) sm
    rw [← end'] at h
    exact le_trans (g.use (Same.refl _ _) b h (Same.refl _ _) wid
      (by rw [end',z];unfold border;omega) l).le (le_of_eq rank)
  · apply Into.le
    refine Packed.into b (Nat.le_refl _) ?_
    intro i li
    change push (f P.a) D i < Y.n
    unfold push; split <;> omega

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Scene.repetition
