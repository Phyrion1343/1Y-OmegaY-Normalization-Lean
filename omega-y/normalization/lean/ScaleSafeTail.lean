import ScaleCrossMark

/-!
The five conditions across the retained suffix of a split.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z L : Nat}
  {K J H P k l : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
def SafeFrom (A : Table) (d i : Nat) (J : Addr) (m : Nat) :=
  ∀ ⦃t⦄, m ≤ t → Touch A i t → TailSafe A d i J t

theorem SafeFrom.later (v : SafeFrom A d i J m) (l : m ≤ t) :
    SafeFrom A d i J t := fun ⦃_⦄ b => v (Nat.le_trans l b)

theorem Ins.safe (v : Ins S A m L) (s : i < m) (u : d < i) (e : S J d i) :
    SafeFrom A d i J (m+L) ↔ SafeFrom S d i J m := by
  constructor
  · intro h t l p
    have q := (v.tail_congr (J:=J) l s u e)
    apply q.mp
    apply h (by rw [push_right l];omega)
    have y := v.paths.mpr p
    rwa [push_left s] at y
  intro h t l p
  obtain ⟨t,rfl⟩ := push_onto (j:=t) L (Nat.le_refl m) (by rw [push_at];exact l)
  have z : m ≤ t := push_order.mp (by rw [push_at];exact l : push m L m ≤ push m L t)
  exact (v.tail_congr z s u e).mpr (h z (v.paths.mp (by rw [push_left s];exact p)))

variable {w : Gate A} {p' : Plan w}

theorem Mark.safe_branch (f : Mark A d i J) (p : Plan w) (l : i ≤ w.a) :
    SafeFrom A d i J p.b := by
  intro t u v
  refine ⟨f.atDesc v,?_⟩
  intro k b e h
  have q : w.last ≤ t := by
    have y := (e.1.earlier w.valid (Nat.lt_of_le_of_lt l p.base) u).trans (.inr p.hit)
    exact Nat.le_of_not_lt (fun g => e.2 ⟨_,g,y⟩)
  exact f.off w l q p.active b e h

theorem Mark.safe_cut (f : Mark A d i J) (p : Plan w) (l : i ≤ w.a)
    (b : Ins S A (w.a+1) (p.cutAt-(w.a+1))) : SafeFrom S d i J (w.a+1) := by
  apply (b.safe (Nat.lt_succ_of_le l) f.parent.path.lt ((b.same (Nat.lt_succ_of_le l)).mp f.label.bit)).mp
  rw [Nat.add_sub_of_le p.first]
  exact (f.safe_branch p l).later p.b_le

theorem Mark.safe_division (f : Mark A d i J)
    (pick : p'.Pick c H) (l : p'.cutAt ≤ x) (v : Division A B c H x) (s : i ≤ c) :
    SafeFrom B d i J (c+1) := by
  have y := pick.within l v
  have a := v.left
  have u := Nat.le_trans s pick.left
  have b := f.parent.path.lt
  have t := p'.hit.lt
  intro j m u'
  rcases Nat.lt_or_ge (x+1) j with z|z
  · obtain ⟨R,h,h'⟩ := v.skipped
    have e := (h.same (Nat.lt_succ_of_le s)).mp f.label.bit
    have q := (h'.safe (Nat.lt_succ_of_le s) b e).mpr
      ((h.safe (Nat.lt_succ_of_le s) b e).mp
        ((f.safe_branch p' u).later (by omega)))
    exact q (by omega) u'
  have cv : Contains B (c+1) j := v.valid.between (.inr v.end_path) m z
  have c' : Contains A i c :=
    ((show Contains B i j from .inr u').earlier
      ((show Contains B c (c+1) from .inr v.clone.path).trans cv) s).change
        v.same.symm (Nat.lt_succ_self _)
  have h : FixedMark A B d i J c H x := by
    refine ⟨f,w.valid,v,c',pick.static,?_,fun ⦃_⦄ g => pick.avoids f g c',f.off w u y p'.active⟩
    intro z;subst c;exact pick.higher f
  rcases Nat.eq_or_lt_of_le m with m|m
  · subst j;exact h.at_clone
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact h.later (by omega) (by omega)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Mark.safe_division
