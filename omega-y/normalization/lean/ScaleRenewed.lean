import ScaleBarrier

/-!
Invariance of contracted addresses under relabeling and renewal of the last root.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem _root_.OmegaY.Normalization.Scale.Addr.on_bound {α : ℕ → Prop}
    (v : k.Valid) (s : ∀ q, q < k.size → α q) : k.On α := by
  induction k with
  | sky => trivial
  | tip P q d ih =>
    exact ⟨ih v.1 (fun b t => s b (t.trans_le (v.2.1.trans (Nat.le_succ _)))),
      s q (Nat.lt_succ_self _)⟩

def Tracks (A B : Table) (o o' f : ℕ → ℕ) (i j q : ℕ) :=
  o q = o' (f q) ∧ (Kept A o i q ↔ Kept B o' j (f q))

theorem tracks_map (t : k.On (Tracks A B o o' f i j)) :
    k.map o = (k.map f).map o' ∧
      (k.On (Kept A o i) ↔ (k.map f).On (Kept B o' j)) := by
  induction k with
  | sky => exact ⟨rfl,Iff.rfl⟩
  | tip P q e ih =>
    obtain ⟨u,v⟩ := ih t.1
    rw [Addr.map_tip,Addr.map_tip,Addr.map_tip,u,t.2.1]
    exact ⟨rfl,and_congr v t.2.2⟩

theorem collapse_map (t : k.On (Tracks A B o o' f i j)) :
    collapse A o i k = collapse B o' j (k.map f) := by
  induction k with
  | sky => rfl
  | tip P q e ih =>
    obtain ⟨u,v⟩ := tracks_map t.1
    rw [Addr.map_tip,collapse,collapse,ih t.1,u,v,t.2.1,t.2.2]

theorem Child.kept_pre (c : Child A d i) (e : o d = o i) (l : q < d) :
    Kept A o d q ↔ Kept A o i q := by
  refine ⟨?_,fun u => u.earlier (.inr c.path)⟩
  intro u r p z v
  rcases p with rfl|p
  · exact u (.inl rfl) l (v.trans e.symm)
  have s := le_of_not_gt (fun t => c.last t p)
  exact u (Contains.earlier (.inr p) (.inr c.path) s) z v

theorem Child.tracks_pre (c : Child A d i) (e : o d = o i)
    (v : k.Valid) (l : k.size ≤ d) : k.On (Tracks A A o o id d i) :=
  Addr.on_bound v (fun _ y => ⟨rfl,c.kept_pre e (y.trans_le l)⟩)

theorem Child.collapse_pre (c : Child A d i) (e : o d = o i)
    (v : k.Valid) (l : k.size ≤ d) :
    collapse A o d k = collapse A o i k := by
  simpa only [Addr.map_id] using collapse_map (c.tracks_pre e v l)

theorem Child.zero_eq (c : Child A d i) (e : o d = o i) (v : P.Valid) (l : P.size ≤ d) :
    collapse A o d (P.tip d 0) = collapse A o i (P.tip d 0) ∧
    collapse A o d (P.tip d 0) = collapse A o i (P.tip i 0) := by
  have s := (tracks_map (c.tracks_pre e v l)).2
  rw [Addr.map_id] at s
  simp only [collapse,c.collapse_pre e v l,ite_self,e]
  rw [s];exact ⟨rfl,rfl⟩

theorem Mark.collapsed (h : Mark A d i J) (e : o d = o i) :
    collapse A o d J = collapse A o i J ∧
    collapse A o d J = collapse A o i (renew d i J) := by
  have b := h.label
  have v := valid b.bit
  rcases b.le.eq_or_lt with r|r
  · cases J with
    | sky => exact (pos b.bit rfl).elim
    | tip P x u =>
      change x = d at r
      subst x
      obtain rfl : u = 0 := h.proper rfl
      rw [renew_self]
      exact h.parent.zero_eq e v.1 v.2.1
  rw [renew_left r]
  have s := h.parent.collapse_pre e v ((Addr.size_eq (pos b.bit)).trans_le r)
  exact ⟨s,s⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Mark.collapsed
