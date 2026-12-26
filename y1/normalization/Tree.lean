import DiffOrder
import Touch

/-! # The bottom forest of an ordered table -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B : Table} {i j a b c t u x k q : Nat}

def Contains (A : Table) (a j : Nat) := a = j ∨ Touch A a j

structure Child (A : Table) (a b : Nat) : Prop where
  path : Touch A a b
  last : ∀ {j}, a < j → ¬ Touch A j b

theorem Contains.le (t : Contains A i j) : i ≤ j :=
  t.elim Nat.le_of_eq (fun e => Nat.le_of_lt e.lt)

theorem Contains.trans (h : Contains A i j) (v : Contains A j t) : Contains A i t := by
  rcases h with rfl|h
  · exact v
  rcases v with rfl|v
  · exact .inr h
  · exact .inr (h.trans v)

theorem Contains.to_touch (h : Contains A i j) (l : i < j) : Touch A i j :=
  h.resolve_left (Nat.ne_of_lt l)

theorem Contains.change (h : Contains A i j) (s : Same B A x) (l : j < x) :
    Contains B i j := h.imp_right (fun v => v.change s l)

theorem Child.change (h : Child A a b) (s : Same B A x) (l : b < x) : Child B a b :=
  ⟨h.path.change s l,fun z v => h.last z (v.change s.symm l)⟩

theorem Ordered.interval (o : Ordered A) (h : Touch A a t)
    (l : a < j) (w : j ≤ t) : Touch A a j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_or_lt_of_le w with e|e
    · rwa [e]
    obtain ⟨k,q,b⟩ := h
    by_cases z : A k q a j
    · exact touch z
    obtain ⟨m,_,_,v,g,u,_⟩ := o e l b z
    exact (ih m g v (Nat.le_trans (Nat.le_of_lt g) w)).trans (touch u)

theorem Ordered.between (o : Ordered A) (h : Contains A a t)
    (l : a ≤ j) (w : j ≤ t) : Contains A a j := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · exact .inl e
  exact .inr (o.interval (h.to_touch (Nat.lt_of_lt_of_le e w)) e w)

theorem Touch.child (h : Touch A a t) :
    ∃ b, Child A a b ∧ Contains A b t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases z : ∃ j, a < j ∧ Touch A j t
    · obtain ⟨j,l,v⟩ := z
      obtain ⟨b,g,w⟩ := ih j v.lt (h.earlier v l)
      exact ⟨b,g,w.trans (.inr v)⟩
    exact ⟨t,⟨h,fun l v => z ⟨_,l,v⟩⟩,.inl rfl⟩

theorem Child.unique (h : Child A a b) (g : Child A a c)
    (v : Contains A b t) (w : Contains A c t) : b = c := by
  rcases Nat.lt_trichotomy b c with e|e|e
  · have z : Touch A b c := by
      rcases w with rfl|w
      · exact v.to_touch e
      · exact (v.to_touch (Nat.lt_trans e w.lt)).earlier w e
    exact False.elim (g.last h.path.lt z)
  · exact e
  have z : Touch A c b := by
    rcases v with rfl|v
    · exact w.to_touch e
    · exact (w.to_touch (Nat.lt_trans e v.lt)).earlier v e
  exact False.elim (h.last g.path.lt z)

/-- Cutting the whole branch off the front separates its private
columns from all later references to the original prefix. -/
theorem Child.free (h : Child A a b) (o : Ordered A) : Free A (a+1) (b-(a+1)) := by
  intro k q i j l u e z
  have v := h.path.lt
  exact h.last l (o.interval (touch z) (by omega) (by omega))

theorem Child.height (h : Child A a b) (o : Ordered A)
    (w : b ≤ t) (z : A k q a t) : A k q a b := by
  rcases Nat.eq_or_lt_of_le w with rfl|e
  · exact z
  by_cases g : A k q a b
  · exact g
  obtain ⟨_,_,_,v,_,u,_⟩ := o e h.path.lt z g
  exact False.elim (h.last v (touch u))

theorem ended_branch (o : Ordered A) (c : Child A a b) (t' : Contains A b x) (l : a < b)
    (u : b ≤ x) (e : ¬ Touch A b (x+1)) :
    Free A (a+1) (x-a) := by
  intro k q i j g t m z
  rcases Nat.lt_or_ge i b with v|v
  · exact c.free o g (by omega) (by omega) z
  apply e
  have w := o.interval (touch z) (show i < x+1 by omega) (by omega)
  rcases Nat.eq_or_lt_of_le v with rfl|v
  · exact w
  · exact (o.between t' (Nat.le_of_lt v) (by omega)).to_touch v |>.trans w

theorem AtMost.promote (h : AtMost A B x) (s : Same A B x) (t : Touch A i x) :
    ∃ j, i ≤ j ∧ Touch B j x := by
  obtain ⟨k,q,b⟩ := t
  by_cases u : B k q i x
  · exact ⟨i,Nat.le_refl _,touch u⟩
  obtain ⟨j,_,_,l,g,_⟩ := h.more s b u
  exact ⟨j,Nat.le_of_lt l,touch g⟩

theorem Short.promote (h : Short A x B x x) (s : Same A B x) (t : Touch A i x) :
    ∃ j, i ≤ j ∧ Touch B j x := AtMost.promote (.inr h) s t

end OneY.Normalization.Table
