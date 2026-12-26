import NoBetween

/-! # Exact order of the last column under an arbitrary prefix packing -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C D X Y : Table} {x i j k q y a d K r : Nat} {f : Stretch}

/-- A specific rightmost difference at address i. -/
structure Diff (A B : Table) (x i : Nat) : Prop where
  bit : ∃ k q, B k q i x ∧ ¬ A k q i x
  right : ∀ {b p v}, i < v → (A b p v x ↔ B b p v x)

def AtMost (A B : Table) (x : Nat) := Match A x B x x ∨ Short A x B x x

namespace Diff

theorem left (h : Diff A B x i) : i < x := by
  obtain ⟨_,_,b,_⟩ := h.bit
  exact lt b

theorem short (h : Diff A B x i) : Short A x B x x := by
  obtain ⟨k,q,b,c⟩ := h.bit
  exact ⟨i,k,q,h.left,b,c,fun ⦃_ _ _⦄ t _ => h.right t⟩

theorem mono (h : Diff A B x i) (s : Same A B x) (e : A k q i x) : B k q i x := by
  obtain ⟨_,_,v,w⟩ := h.bit
  exact nested_bits s.symm h.left v e w

theorem map (h : Diff A B x i) (l : Packed A X f (x+1))
    (u : Packed B Y f (x+1)) (s : Same X Y (f x)) (t : f.Thin x) :
    Diff X Y (f x) (f i) := by
  obtain ⟨k,q,v,w⟩ := h.bit
  refine ⟨⟨_,_,(u.image (Nat.lt_succ_self _)).mpr v,
    fun a' => w ((l.image (Nat.lt_succ_self _)).mp a')⟩,?_⟩
  intro k q j g
  by_cases z : q ≤ j ∧ j < f x
  · have m := t z.2
    rw [l (Nat.lt_succ_self _) m,u (Nat.lt_succ_self _) m,h.right (f.follows g),
      admit_same s (f.strict m) (f.strict (Nat.lt_of_le_of_lt (f.dn_mono z.1) m))]
  exact iff_of_false (fun e => z ⟨le e,lt e⟩) (fun e => z ⟨le e,lt e⟩)

theorem unique (h : Diff A B x i) (g : Diff A B x j) : i = j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · obtain ⟨_,_,b,c⟩ := g.bit
    exact False.elim (c ((h.right l).mpr b))
  · exact l
  obtain ⟨_,_,b,c⟩ := h.bit
  exact False.elim (c ((g.right l).mpr b))

end Diff

theorem Short.diff (h : Short A x B x x) : ∃ i, Diff A B x i := by
  obtain ⟨i,k,q,_,v,w,t⟩ := h
  refine ⟨i,⟨k,q,v,w⟩,?_⟩
  intro k q j g
  exact ⟨fun a => (t g (lt a)).mp a,fun b => (t g (lt b)).mpr b⟩

theorem Short.map (h : Short A x B x x) (l : Packed A X f (x+1))
    (u : Packed B Y f (x+1)) (s : Same X Y (f x)) (t : f.Thin x) :
    Short X (f x) Y (f x) (f x) := by
  obtain ⟨i,w⟩ := h.diff
  exact (w.map l u s t).short

theorem AtMost.block (h : AtMost A B x) (s : Same A B x) : ¬ Short B x A x x := by
  rcases h with h|h
  · exact fun t => t.miss h.symm
  · exact h.asymm s

theorem AtMost.more (h : AtMost A B x) (s : Same A B x) (v : A k q i x)
    (u : ¬ B k q i x) : ∃ j K r, i < j ∧ B K r j x ∧ ¬ A K r j x := by
  rcases h with h|h
  · exact False.elim (u (h.all.mp v))
  obtain ⟨j,t⟩ := h.diff
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact ⟨j,by obtain ⟨_,_,b,c⟩ := t.bit;exact ⟨_,_,e,b,c⟩⟩
  · subst i;exact False.elim (u (t.mono s v))
  · exact False.elim (u ((t.right e).mp v))

theorem Diff.between (h : Diff A B x i) (g : Diff A X x j)
    (u : AtMost X B x) (s : Same X B x) : j ≤ i := by
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨_,_,b,c⟩ := g.bit
  obtain ⟨z,_,_,t,v,w⟩ := u.more s b (fun e => c ((h.right l).mpr e))
  exact w ((g.right t).mp ((h.right (Nat.lt_trans l t)).mpr v))

theorem Peak.diff (p : Peak A x K r y) : Diff p.down A x y := by
  refine ⟨⟨_,_,p.bit,fun a =>
    ((p.right_iff (Nat.le_refl _)).mp a).2 ⟨rfl,rfl,rfl⟩⟩,?_⟩
  intro k q i l
  rw [p.right_iff (Nat.le_of_lt l)]
  exact and_iff_left (fun h => Nat.ne_of_gt l h.1)

end OneY.Normalization.Table
