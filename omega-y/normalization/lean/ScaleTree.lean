import ScaleMismatch

/-!
Bottom ancestors form intervals. The projected column and the return seam share the required child.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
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
    obtain ⟨k,b⟩ := h
    by_cases z : A k a j
    · exact touch z
    obtain ⟨m,_,v,g,u,_⟩ := o e l b z
    exact (ih m g v (Nat.le_trans (Nat.le_of_lt g) w)).trans (touch u)

theorem Ordered.between (o : Ordered A) (h : Contains A a t)
    (l : a ≤ j) (w : j ≤ t) : Contains A a j := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · exact .inl e
  exact .inr (o.interval (h.to_touch (Nat.lt_of_lt_of_le e w)) e w)

theorem BelowCol.child (h : Touch A a t) :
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
  intro k i j l u e z
  have v := h.path.lt
  exact h.last l (o.interval (touch z) (by omega) (by omega))

theorem Child.height (h : Child A a b) (o : Ordered A)
    (w : b ≤ t) (z : A P a t) : A P a b := by
  rcases Nat.eq_or_lt_of_le w with rfl|e
  · exact z
  by_cases g : A P a b
  · exact g
  obtain ⟨_,_,v,_,u,_⟩ := o e h.path.lt z g
  exact False.elim (h.last v (touch u))

theorem ended_branch (o : Ordered A) (c : Child A a b) (t' : Contains A b x) (l : a < b)
    (u : b ≤ x) (e : ¬ Touch A b (x+1)) :
    Free A (a+1) (x-a) := by
  intro k i j g t m z
  rcases Nat.lt_or_ge i b with v|v
  · exact c.free o g (by omega) (by omega) z
  apply e
  have w := o.interval (touch z) (show i < x+1 by omega) (by omega)
  rcases Nat.eq_or_lt_of_le v with rfl|v
  · exact w
  · exact (o.between t' (Nat.le_of_lt v) (by omega)).to_touch v |>.trans w

theorem AtMost.promote (h : AtMost A B x) (_s : Same A B x) (t : Touch A i x) :
    ∃ j, i ≤ j ∧ Touch B j x := by
  obtain ⟨k,b⟩ := t
  by_cases u : B k i x
  · exact ⟨i,Nat.le_refl _,touch u⟩
  obtain ⟨j,_,l,_,g,_⟩ := h (lt b) b u
  exact ⟨j,Nat.le_of_lt l,touch g⟩

theorem Short.promote (h : Short A x B x x) (s : Same A B x) (t : Touch A i x) :
    ∃ j, i ≤ j ∧ Touch B j x := AtMost.promote h.1 s t

namespace Mismatch
variable {p : Peak G m K a}
local notation "L" => ((n+1)*(m-a))

theorem same (h : Mismatch p X Z x n) : Same X G m :=
  (h.front.restrict (Nat.le_succ _)).trans p.down_same

theorem seam (h : Mismatch p X Z x n) (l : i ≤ a) :
    X P i (a+L) ↔ p.down P i m := by
  refine (h.prior.symm (Nat.add_lt_add_right h.first _)).trans ?_
  rw [h.border_eq];exact h.tiles.seam p (Nat.le_succ _) l

theorem root (h : Mismatch p X Z x n) (b : Touch p.down a m) : Touch X a (a+L) := by
  obtain ⟨_,e⟩ := b
  exact touch ((h.seam (Nat.le_refl _)).mpr e)

theorem old (h : Mismatch p X Z x n) (b : Touch p.down a m) : Touch X a x :=
  h.ordered.interval (b.change h.front (Nat.lt_succ_self _)) h.first h.last

theorem last_path (h : Mismatch p X Z x n) (b : Touch p.down a m) :
    Touch X (a+L) (x+L) := by
  obtain ⟨k,v⟩ := h.old b
  have t := (h.repeated.base (Nat.lt_succ_self _)).mpr v
  rw [push_at,push_right (Nat.le_of_lt h.first)] at t
  obtain ⟨i,g,z⟩ := Short.promote h.lost h.prior (touch t)
  rcases Nat.eq_or_lt_of_le g with e|e
  · rwa [e]
  have c := z.lt
  have e' : i = push a L (i-L) := by rw [push_right (by omega : a ≤ i-L)];omega
  have pre := h.ordered.interval (touch v) (show a < i-L by omega) (by omega)
  obtain ⟨_,w⟩ := pre
  have z' := (h.self.base (show i-L < x by omega)).mpr w
  rw [push_at,← e'] at z'
  exact (touch z').trans z

theorem branch (h : Mismatch p X Z x n) (v : Touch p.down a m) :
    ∃ b, Child X a b ∧ Contains X b (a+L) ∧ Touch X b (x+L) ∧ b ≤ m := by
  obtain ⟨b,z,e⟩ := (h.root v).child
  have t := h.last_path v
  have u := e.le
  refine ⟨b,z,e,(e.trans (.inr t)).to_touch (Nat.lt_of_le_of_lt u t.lt),?_⟩
  apply Nat.le_of_not_lt
  intro j
  have u' := z.path.lt
  have l := h.border_eq
  rcases Nat.eq_zero_or_pos n with ne|ne
  · rw [ne] at l u
    simp only [border,Nat.zero_mul,Nat.add_zero] at l
    omega
  have h' := h.tiles.returns_at ne (Nat.le_succ _) v
  rw [← l] at h'
  have v' := h'.change h.prior.symm (Nat.add_lt_add_right h.first _)
  exact z.last p.left (h.ordered.interval v' j u)

theorem uses (h : Mismatch p X Z x n) (v : Touch p.down a m)
    {y} (u : Peak F x P y) (o : Same F X x) (l : Short X x F x x) :
    ∃ c, a < c ∧ c ≤ x ∧ (Touch F c x ∨ (c = x ∧ Touch u.down y x)) := by
  rcases Nat.lt_or_ge a y with t|t
  · exact ⟨y,t,Nat.le_of_lt u.left,.inl (touch u.bit)⟩
  have g : AtMost X u.down x := u.no_between o.symm h.ordered l
  obtain ⟨i,iw,s⟩ := AtMost.promote g (o.symm.trans u.down_same.symm) (h.old v)
  exact ⟨x,h.first,Nat.le_refl _,.inr ⟨rfl,u.lower_touch (Nat.le_trans t iw) s⟩⟩

end Mismatch

end Table

end OmegaY.Normalization.Scale
