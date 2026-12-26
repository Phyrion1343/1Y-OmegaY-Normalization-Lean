import OldAtCut

/-! # Fixed marks throughout the entire retained suffix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace FixedMark
variable (w : FixedMark A B d i J r a H g x)
include w

theorem old_position (l : a < t) (u : t ≤ x) (v : Edge B j (t+1) k d) (b : A k d d i)
    (m : ¬Edge A d i k d ∨ TallAt B j k d (t+1)) (e : i ≤ j) :
    ∃ p, i ≤ p ∧ Edge A p t k d ∧ (TallAt B j k d (t+1) → TallAt A p k d t) := by
  have z := w.lt_a
  have c := w.div
  rcases Nat.lt_trichotomy j a with y|y|y
  · refine ⟨j,e,⟨(c.prefix_bit l u y).mp v.bit,
      fun ⦃_ _⦄ q => v.high ((c.prefix_bit l u y).mpr q)⟩,?_⟩
    intro f
    have q := f.earlier c.valid y (Nat.le_succ_of_le (Nat.le_of_lt l))
    exact (q.change_prefix c.same.symm (Nat.lt_succ_self _)).trans
      (.inr (c.high.1.earlier w.ord l u).path)
  · subst j
    have m' := (c.middle_bit l u).mp v.bit
    exact ⟨a,e,w.old_at_cut l u v m b,
      fun _ => (c.high.1.earlier w.ord l u).lower_key (c.cap m'.1)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have l' : a ≤ j := by omega
  refine ⟨j,Nat.le_trans w.left l',?_,fun f => c.sees_tall w.ord l' u (r:=d)
    (by rw [push_left 1 z];exact f)⟩
  rcases Nat.eq_or_lt_of_le l' with j'|j'
  · subst j;exact w.old_at_new b l u v
  have q := c.old_image l u v.bit
  rw [pull_left 1 (Nat.le_of_lt z),show pull a 1 j.succ = j by unfold pull;split <;> omega] at q
  refine ⟨q,?_⟩
  intro K s p
  rcases c.preserve_bit j' u p with g'|⟨g',f⟩
  · have t' := v.high g'
    have : s ≤ push a 1 s := by unfold push;split <;> omega
    omega
  have := v.high f;omega

theorem later (l : a < t) (u : t ≤ x) :
    TailSafe B d i J r (t+1) := by
  have b := w.div
  have y := b.path l u
  have m := w.start
  have z := w.lt_a
  refine ⟨⟨?_,fun ⦃_ _⦄ => w.left_face l u,?_⟩,
    w.through_clone (.inr y) (Nat.succ_le_succ u)⟩
  · intro h;exact False.elim (h.last m y)
  intro k j e a' h
  have f := (b.same w.start).mp e
  constructor
  · intro n
    have z' : ¬Edge A d i k d := fun t' => n (t'.change b.same m)
    obtain ⟨p,p',q,_⟩ := w.old_position l u h f (.inl z') a'
    obtain ⟨v,r⟩ := (w.prev.old f p' (w.past l u) q).1 z'
    exact ⟨w.early_last l u v,b.fixed_top l u z r⟩
  intro p
  obtain ⟨_,p',q,v⟩ := w.old_position l u h f (.inr p) a'
  obtain ⟨f',r⟩ := (w.prev.old f p' (w.past l u) q).2 (v p)
  exact ⟨fun h' => f' ((b.leaf w.ord (Nat.le_of_lt l) u).mp h'),b.fixed_top l u z r⟩
end FixedMark
def SafeFrom (A : Table) (d i J r m : Nat) :=
  ∀ ⦃t⦄, m ≤ t → Touch A i t → TailSafe A d i J r t

theorem SafeFrom.later (v : SafeFrom A d i J r m) (l : m ≤ t) :
    SafeFrom A d i J r t := fun ⦃_⦄ b => v (Nat.le_trans l b)

theorem Ins.safe (v : Ins S A m L) (s : i < m) (u : d < i) (e : r ≤ d) :
    SafeFrom A d i J r (m+L) ↔ SafeFrom S d i J r m := by
  constructor
  · intro h t l p
    have q := (v.tail_congr (J:=J) l s u e)
    apply q.mp
    apply h (by rw [push_right _ l];omega)
    have y := v.paths.mpr p
    rwa [push_left _ s] at y
  intro h t l p
  obtain ⟨t,rfl⟩ := push_onto (j:=t) L (Nat.le_refl m) (by rw [push_base];exact l)
  have z : m ≤ t := push_order.mp (by rw [push_base];exact l : push m L m ≤ push m L t)
  exact (v.tail_congr z s u e).mpr (h z (v.paths.mp (by rw [push_left _ s];exact p)))

variable {w : Gate A} {p' : Plan w}

theorem Mark.safe_branch (f : Mark A d i J r) (p : Plan w) (l : i ≤ w.a) :
    SafeFrom A d i J r p.b := by
  intro t u v
  refine ⟨f.atDesc v,?_⟩
  intro k b e h
  have q : w.last ≤ t := by
    have y := (e.1.earlier w.valid (Nat.lt_of_le_of_lt l p.base) u).trans (.inr p.hit)
    exact Nat.le_of_not_lt (fun g => e.2 ⟨_,g,y⟩)
  exact f.off w l q p.active b e h

theorem Mark.safe_cut (f : Mark A d i J r) (p : Plan w) (l : i ≤ w.a)
    (b : Ins S A (w.a+1) (p.cutAt-(w.a+1))) : SafeFrom S d i J r (w.a+1) := by
  apply (b.safe (Nat.lt_succ_of_le l) f.parent.path.lt (le f.label.bit)).mp
  rw [Nat.add_sub_of_le p.first]
  exact (f.safe_branch p l).later p.b_le

theorem Mark.safe_division (f : Mark A d i J r)
    (pick : p'.Pick c H g) (l : p'.cutAt ≤ x) (v : Division A B c H g x) (s : i ≤ c) :
    SafeFrom B d i J r (c+1) := by
  have y := pick.within l v
  have a := v.left
  have u := Nat.le_trans s pick.left
  have b := f.parent.path.lt
  have e := le f.label.bit
  have t := p'.hit.lt
  intro j m u'
  rcases Nat.lt_or_ge (x+1) j with z|z
  · obtain ⟨R,h,h'⟩ := v.skipped
    have q := (h'.safe (Nat.lt_succ_of_le s) b e).mpr
      ((h.safe (Nat.lt_succ_of_le s) b e).mp
        ((f.safe_branch p' u).later (by omega)))
    exact q (by omega) u'
  have cv : Contains B (c+1) j := v.valid.between (.inr v.end_path) m z
  have c' : Contains A i c :=
    ((show Contains B i j from .inr u').earlier
      ((show Contains B c (c+1) from .inr v.clone.path).trans cv) s).change
        v.same.symm (Nat.lt_succ_self _)
  have h : FixedMark A B d i J r c H g x := by
    refine ⟨f,w.valid,v,c',pick.static,?_,f.off w u y p'.active⟩
    intro z;subst c;exact pick.higher f
  rcases Nat.eq_or_lt_of_le m with m|m
  · subst j;exact h.at_clone
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact h.later (by omega) (by omega)

end OneY.Normalization.Table
