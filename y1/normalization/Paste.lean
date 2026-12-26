import Accept
import LocalGate

/-! # Moving a suffix to a projected prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {S A T F X : Table} {m b j t d e a x y k q i : Nat}

theorem Same.short (s : Same X A (x+1)) (h : Short X x F x x) :
    Short A x F x x := by
  obtain ⟨i,k,q,l,b,c,z⟩ := h
  exact ⟨_,_,_,l,b,fun e => c ((s (Nat.lt_succ_self _)).mpr e),
    fun ⦃_ _ _⦄ u v => (s (Nat.lt_succ_self _)).symm.trans (z u v)⟩

theorem Accept.self (h : Ins S A m d) (o : Ordered A) : Accept S (A.take (m+d)) m := by
  intro j t l w u _
  rw [take_n] at w
  apply (h.allowed o l (by rw [push_right _ u];omega : j ≤ push m d t)).change
    (take_same _ _) (by omega)

theorem Accept.part (h : Ins S A m d) (o : Ordered A) (pre : Same F A x)
    (n : F.n = x+1) (s : Short A x F x x)
    (later : ∀ j, m+d < j → j ≤ x → Touch A (m+d) j) : Accept S F m := by
  intro j t l w u _
  rw [n] at w
  have allow : Allows S A m j t := by
    rcases Nat.lt_or_ge (m+d) j with b|b
    · exact allows_touch (later j b (Nat.le_of_lt_succ w)) (by omega) S t
    exact h.allowed o l (by rw [push_right _ u];omega)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with e|e
  · subst j
    exact allow.larger s l pre.symm
  exact allow.change pre e

theorem Accept.project (h : Ins S A (a+1) d) (o : Ordered A) (pre : Same F A x)
    (n : F.n = x+1) (s : Short A x F x x) (l : x ≤ a+1+d ∨ Touch A (a+1+d) x) :
    Accept S F (a+1) :=
  part h o pre n s fun _ b w => o.interval (l.resolve_left (by omega)) b w

/-- Result of replacing the prefix before a retained or untouched
suffix. It is uniquely determined. -/
structure Paste (S F A : Table) (m : Nat) : Prop where
  size : m ≤ F.n
  ins : Ins S A m (F.n-m)
  start : Same A F F.n

theorem Paste.len (p : Paste S F A m) : m+(F.n-m) = F.n :=
  Nat.add_sub_of_le p.size

theorem Paste.enough (p : Paste S F A m) : F.n ≤ A.n := by
  have l := p.ins.size
  rw [p.ins.width];omega

theorem Paste.prefix (p : Paste S F A m) : A.take (m+(F.n-m)) = F := by
  rw [p.len];exact take_eq p.start p.enough rfl

theorem Paste.unique {B : Table} (p : Paste S F A m) (q : Paste S F B m) : A = B :=
  p.ins.unique q.ins (by rw [p.len];exact p.start.trans q.start.symm)

theorem Paste.build (h : Same F S m) (l : m ≤ F.n) (w : m ≤ S.n) :
    ∃ A, Paste S F A m := by
  obtain ⟨A,u,t⟩ := Ins.build h (d:=F.n-m) (by omega) w
  rw [Nat.add_sub_of_le l] at t
  exact ⟨A,l,u,t⟩

theorem Paste.ordered (p : Paste S F A m) (o : Ordered S)
    (u : Ordered F) (v : Accept S F m) : Ordered A :=
  p.ins.paste_ordered o (by rw [p.prefix];exact u) (by rw [p.prefix];exact v)

theorem Paste.advance (p : Paste S F A m) (h : Same F X x) (s : Short X x F x x)
    (n : F.n = x+1) : Same A X x ∧ Short X x A x x := by
  have t := p.start
  rw [n] at t
  obtain ⟨i,k,q,l,b,c,z⟩ := s
  exact ⟨(t.restrict (Nat.le_succ _)).trans h,_,_,_,l,(t (Nat.lt_succ_self _)).mpr b,c,
    fun ⦃_ _ _⦄ u v => (z u v).trans (t (Nat.lt_succ_self _)).symm⟩

end OneY.Normalization.Table
