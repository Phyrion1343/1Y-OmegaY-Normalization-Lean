import ScaleAssembly

/-!
Consecutive available addresses. Immediately below a zero degree, the prior address has an earlier last column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem first_prefix (o : Ordered A) (u : (Q.tip p 0).Valid)
    (v : Loc A k.q k) (l : p ≤ k.q) (s : k < Q.tip p 0)
    (e : MatchBelow A p k.q k) :
    ∃ g, A g g.q p ∧ k < g ∧ g < Q.tip p 0 := by
  induction k with
  | sky => exact (v.pos rfl).elim
  | tip P i b ih =>
    have j := Addr.peel_zero v.valid u s l
    have h := v.prefix.resolve_left (by rintro rfl;exact j.not_ge (Addr.le_sky _))
    have m := e.extend l
    rcases lt_or_ge P.q p with f|f
    · have z : A P P.q p := by
        change p ≤ i at l
        rcases l.eq_or_lt with rfl|l
        · exact h
        exact available (.inl o) l h f (fun t y => m t y)
      exact ⟨_,z,Addr.tip_lt _ _ _,j⟩
    have z : MatchBelow A p P.q P := fun ⦃_ _⦄ t y =>
      (branch h (t.trans_le f) y.le).symm.trans (m t y)
    obtain ⟨g,w,r,b'⟩ := ih (loc h) f j z
    exact ⟨_,w,(Addr.tip_lt _ _ _).trans r,b'⟩

theorem inner_neighbor (o : Ordered A) (s : Loc A a k) (v : Loc A a H)
    (q : H.deg = 0) (l : H.q ≤ k.q) (u : k < H) :
    ∃ g, Loc A a g ∧ k < g ∧ g < H := by
  cases H with
  | sky => exact (v.pos rfl).elim
  | tip Q p b =>
    obtain rfl : b = 0 := q
    change p ≤ k.q at l
    have m : MatchBelow A p k.q k := by
      intro g j e t
      have h : A g j k.q ↔ A g j a := by
        rcases s.root.eq_or_lt with y|y
        · rw [y]
        exact (branch (s.source y) (e.trans_le l) t.le).symm
      apply h.trans
      rcases (show p ≤ a from v.root).eq_or_lt with y|y
      · rw [y]
      exact branch (v.source y) e (t.trans u).le
    obtain ⟨g,w,r,z⟩ := first_prefix o v.valid (Loc_self s) l u m
    refine ⟨_,?_,r,z⟩
    rcases (show p ≤ a from v.root).eq_or_lt with y|y
    · rw [← y];exact Loc.of_bit w
    exact (Loc.of_bit w).move (v.source y) z.le

theorem Gate.adjacent {w : Gate A} (g : w.H.deg = 0) (v : Edge A w.a w.anchor k) :
    k.q < w.H.q := by
  by_contra! t
  obtain ⟨_,s,u,z⟩ := inner_neighbor w.valid (loc v.bit) w.row g t (w.anchor_bound v.bit)
  exact u.not_ge (v.high (w.predecessor s z))

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Gate.adjacent
