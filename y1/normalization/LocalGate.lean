import Tree
import Mismatch
import NextCol

/-! # Root paths and the locally reachable controller at a first mismatch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A G W F X Z : Table} {a m r K n x k q i b c j : Nat}

/-- G is reachable from the prefix through x with its last entry
incremented. This can be checked by an ordinary prefix scan. -/
def Local (X G : Table) (x : Nat) :=
  ∃ W L s y, ∃ u : Peak W x L s y,
    Ordered W ∧ W.n = x+1 ∧ u.down = X.take (x+1) ∧ Comes G W

theorem Local.reach (h : Local X G x) (s : Same F X x) (b : Short X x F x x)
    (o : Ordered F) (w : F.n = x+1) : Comes G F := by
  obtain ⟨W,_,_,_,u,ordered,width,g,comp⟩ := h
  have v := (take_same X (x+1))
  rw [← g] at v
  have e := s.trans ((v.symm.restrict (Nat.le_succ _)).trans u.down_same)
  obtain ⟨i,k,q,l,b',p,t⟩ := b
  have d : Short u.down x F x x :=
    ⟨i,k,q,l,b',fun b'' => p ((v (Nat.lt_succ_self _)).mp b''),
      fun ⦃_ _ _⦄ u' v' => (v (Nat.lt_succ_self _)).trans (t u' v')⟩
  exact comp.trans ((u.next e d o).comes e.symm ordered o width w)

namespace Mismatch
variable {p : Peak G m K r a}
local notation "L" => ((n+1)*(m-a))

theorem same (h : Mismatch p X Z x n) : Same X G m :=
  (h.front.restrict (Nat.le_succ _)).trans p.down_same

theorem seam (h : Mismatch p X Z x n) (l : i ≤ a) :
    X k q i (a+L) ↔ p.down k q i m := by
  refine (h.prior.symm (Nat.add_lt_add_right h.first _)).trans ?_
  rw [h.border_eq];exact h.tiles.seam p (Nat.le_succ _) l

theorem root (h : Mismatch p X Z x n) (b : Touch p.down a m) : Touch X a (a+L) := by
  obtain ⟨_,_,e⟩ := b
  exact touch ((h.seam (Nat.le_refl _)).mpr e)

theorem old (h : Mismatch p X Z x n) (b : Touch p.down a m) : Touch X a x :=
  h.ordered.interval (b.change h.front (Nat.lt_succ_self _)) h.first h.last

theorem last_path (h : Mismatch p X Z x n) (b : Touch p.down a m) :
    Touch X (a+L) (x+L) := by
  obtain ⟨k,q,v⟩ := h.old b
  have t := (shift_image h.repeated (Nat.lt_succ_self _)).mpr v
  rw [push_base,push_right _ (Nat.le_of_lt h.first)] at t
  obtain ⟨i,g,z⟩ := h.lost.promote h.prior (touch t)
  rcases Nat.eq_or_lt_of_le g with e|e
  · rwa [e]
  have c := z.lt
  have e' : i = push a L (i-L) := by rw [push_right _ (by omega : a ≤ i-L)];omega
  have pre := h.ordered.interval (touch v) (show a < i-L by omega) (by omega)
  obtain ⟨_,_,w⟩ := pre
  have z' := (shift_image h.self (show i-L < x by omega)).mpr w
  rw [push_base,← e'] at z'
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
    {y} (u : Peak F x k q y) (o : Same F X x) (l : Short X x F x x) :
    ∃ c, a < c ∧ c ≤ x ∧ (Touch F c x ∨ (c = x ∧ Touch u.down y x)) := by
  rcases Nat.lt_or_ge a y with t|t
  · exact ⟨y,t,Nat.le_of_lt u.left,.inl (touch u.bit)⟩
  have g : AtMost X u.down x := u.floor o.symm l h.ordered
  obtain ⟨i,iw,s⟩ := g.promote (o.symm.trans u.down_same.symm) (h.old v)
  exact ⟨x,h.first,Nat.le_refl _,.inr ⟨rfl,u.lower_touch (Nat.le_trans t iw) s⟩⟩

end Mismatch

end OneY.Normalization.Table
