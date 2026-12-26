import ScaleSpliceFunds

/-!
Order preservation for contractions that may raise an origin. A strict rise remains visible through any later suffix of the address.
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
structure Rises (A B : Table) (o o' f : ℕ → ℕ) (i j : ℕ) : Prop where
  lift : ∀ ⦃q⦄, Contains A q i → o q ≤ o' (f q)
  back : ∀ ⦃q⦄, Contains A q i → Kept B o' j (f q) → Kept A o i q
  fix : ∀ ⦃q⦄, Contains A q i → o q = o' (f q) → Kept A o i q → Kept B o' j (f q)

theorem Rises.pre (h : Rises A B o o' f i j) (c : k.On (fun q => Contains A q i))
    (z : (k.map f).On (Kept B o' j)) : k.On (Kept A o i) := by
  induction k with
  | sky => trivial
  | tip P q d ih => exact ⟨ih c.1 z.1,h.back c.2 z.2⟩

theorem collapse_tip_le (A : Table) (o : ℕ → ℕ) (i q d : ℕ) (P : Addr) :
    collapse A o i (P.tip q d) ≤ collapse A o i P := by
  rw [collapse]
  split
  · next e => rw [collapse_full e];exact (Addr.tip_lt _ _ _).le
  exact le_rfl

theorem Rises.compare (h : Rises A B o o' f i j) (v : Chart A o n M)
    (l : Live A i) (u : k.Valid) (c : k.On (fun q => Contains A q i)) :
    k.On (Tracks A B o o' f i j) ∨
      (¬k.On (Kept A o i) ∧ ¬(k.map f).On (Kept B o' j) ∧
        collapse A o i k = collapse B o' j (k.map f)) ∨
      collapse A o i k < collapse B o' j (k.map f) := by
  induction k with
  | sky => exact .inl trivial
  | tip P q d ih =>
    have b : Contains A q i := c.2
    rcases ih u.1 c.1 with y|⟨y,t,e⟩|y
    · rcases (h.lift b).eq_or_lt with e|e
      · exact .inl ⟨y,e,h.fix b e,h.back b⟩
      by_cases z : P.On (Kept A o i)
      · obtain ⟨a',t⟩ := tracks_map y
        right;right
        rw [Addr.map_tip,collapse,collapse,if_pos z,if_pos (t.mp z),a']
        exact Addr.tip_left _ e _ _
      have t := mt (tracks_map y).2.mpr z
      exact .inr (.inl ⟨fun p => z p.1,fun p => t p.1,by
        rw [Addr.map_tip,collapse,collapse,if_neg z,if_neg t,collapse_map y]⟩)
    · exact .inr (.inl ⟨fun p => y p.1,fun p => t p.1,by
        rw [Addr.map_tip,collapse,collapse,if_neg y,if_neg t,e]⟩)
    right;right
    have a := (collapse_tip_le A o i q d P).trans_lt y
    conv_rhs => rw [Addr.map_tip,collapse]
    split
    · next z =>
      have s := h.pre c.1 z
      have t : P.On (Final A o i) := c.1.join s
      rw [collapse_full s,collapse_full z] at y
      have pr := v.tags.increasing v.ord l
      apply lt_of_le_of_lt (collapse_tip_le A o i q d P)
      rw [collapse_full s]
      refine Addr.lt_tip (pr.valid t u.1) ?_ y _
      rw [Addr.map_size]
      by_cases e : P = .sky
      · exact .inl e
      have root := t.last e
      have p : P.q < q := by have t := u.2.1;rw [Addr.size_eq e] at t;exact t
      have y' := v.tags.along v.ord (root.1.earlier b p.le) (b.live v.ord l)
      exact .inr ((y'.lt_of_ne (root.2 b p)).trans_le (h.lift b))
    exact a

theorem Rises.price_le (h : Rises A B o o' f i j) (v : Chart A o n M)
    (l : Live A i) (u : Loc A i k) :
    price A o i k ≤ price B o' j (k.map f) := by
  apply WithBot.coe_le_coe.mpr
  rcases h.compare v l u.valid (chain_support u (.inl rfl)) with a|⟨_,_,e⟩|t
  · exact (collapse_map a).le
  · exact e.le
  exact t.le

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Rises.price_le
