import ScaleMovedMark

/-!
The source function on the retained suffix.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w L : Nat}
  {K J H P k l : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem pull_before (l : i ≤ a) : pull a d i = i := by
  unfold pull;split <;> omega

def TailTags (A : Table) (o : Nat → Nat) (n m : Nat) :=
  ∀ ⦃i⦄, m ≤ i → Live A i → TaggedAt A o n i

variable {o p' : Nat → Nat}

theorem Tagged.tail (v : Tagged A o n) (m : Nat) : TailTags A o n m :=
  fun ⦃_⦄ _ b => v b

theorem Ins.drop_tags (v : Ins S A m L) (ord : Ordered A) (h : TailTags A o n (m+L)) :
    TailTags S (fun i => o (push m L i)) n m := by
  intro i l u
  have g := (v.live_at l).mpr u
  exact v.back_tag ord l (h (by rw [← push_at m L];exact push_order.mpr l) g)

theorem Ins.give_tags (v : Ins S A m L) (h : TailTags S o n m)
    (f : ∀ i, p' (push m L i) = o i) : TailTags A p' n (m+L) := by
  intro i l u
  obtain ⟨j,rfl⟩ := push_onto (j:=i) L (Nat.le_refl m) (by rw [push_at];exact l)
  have y : m ≤ j := push_order.mp (by rw [push_at];exact l : push m L m ≤ push m L j)
  exact v.next_tag y (h y ((v.live_at y).mp u)) (f j) (fun ⦃_⦄ _ => f _)

theorem Paste.give_tags (v : Paste S F A m) (h : TailTags S o n m)
    (f : ∀ i, p' (push m (F.n-m) i) = o i) : TailTags A p' n F.n :=
  by have t := v.ins.give_tags h f; rwa [v.len] at t

theorem Child.only_parent (h : Child A d i) (z : Child A a i) : d = a := by
  rcases Nat.lt_trichotomy d a with t|t|t
  · exact False.elim (h.last t z.path)
  · exact t
  exact False.elim (z.last t h.path)

theorem Division.outside_tags (v' : Division A B a H x) (oA : Ordered A) (tags : Tagged A o n) :
    TailTags B (fun i => o (pull a 1 i)) n (x+1+1) := by
  obtain ⟨S,p,u⟩ := v'.skipped
  have l := v'.left
  have b := u.give_tags (p.drop_tags oA (tags.tail _)) (p':=fun i => o (pull a 1 i)) (by
    intro i
    apply congrArg o
    rcases Nat.lt_or_ge i (a+1) with g'|g'
    · rw [push_left g',pull_before (Nat.le_of_lt_succ g'),push_left g']
    rw [push_right g',push_right g']
    unfold pull;split <;> omega)
  rwa [show a+1+(x+1-a) = x+1+1 by omega] at b

theorem Division.tail_tags (v' : Division A B a H x) (w : Ordered A)
    (quiet : Static A a H) (ad : Admissible a H) (tags : Tagged A o n) :
    TailTags B (fun i => o (pull a 1 i)) n (a+1) := by
  intro i l u
  rcases Nat.lt_or_ge (x+1) i with z|z
  · exact v'.outside_tags w tags z u
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have il : a ≤ i := by omega
  have iu : i ≤ x := by omega
  have t := (v'.leaf w il iu).mp u
  have v := tags t
  have m : pull a 1 (i+1) = i := by rw [← push_right il,pull_push]
  refine ⟨by simp only [m];exact v.bound,?_⟩
  intro d c
  rw [m]
  rcases Nat.eq_or_lt_of_le il with y|y
  · subst i
    rw [c.only_parent v'.clone,pull_before (Nat.le_refl _)]
    exact ⟨Nat.le_refl _,fun _ => ⟨_,v'.mark w quiet ad⟩⟩
  have b : a+1 ≤ d := Nat.le_of_not_lt fun e => c.last e (v'.path y iu)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have l' : a ≤ d := by omega
  rw [show pull a 1 d.succ = d by unfold pull;split <;> omega]
  have h := v.above ((v'.branch w l' iu).mp c)
  refine ⟨h.1,?_⟩
  intro e
  obtain ⟨_,p⟩ := h.2 e
  have z' : i < x := by
    rcases Nat.eq_or_lt_of_le iu with u'|u'
    · subst i;exact False.elim (v'.high.skip w y (Nat.le_refl _) t)
    exact u'
  exact ⟨_,v'.moved_mark w l' z' p⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.tail_tags
