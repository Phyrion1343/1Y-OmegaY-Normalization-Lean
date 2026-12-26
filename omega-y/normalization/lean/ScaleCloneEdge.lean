import ScaleEnding

/-!
A split creates one new parent, and all direct children of this parent begin strictly higher. Every bit past the split points back to its old address.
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
local notation "μ" => push a 1
local notation "π₀" => pull a 1

namespace Division
variable (v' : Division A B a H x)
include v'
theorem closed (l : a < i) (u : i ≤ x+1) (b : Touch B i j) : j ≤ x+1 := by
  obtain ⟨_,_,v⟩ := v'.skipped
  have z := v'.left
  obtain ⟨_,h⟩ := b
  exact Nat.le_of_not_lt fun d => v.free l (by omega) (by omega) h

theorem stops (l : a < i) (u : i ≤ x+1) : LastIn B i (x+1) :=
  fun b => Nat.not_succ_le_self _ (v'.closed l u b)

theorem clone : Child B a (a+1) :=
  ⟨touch v'.link,fun l t => Nat.not_le_of_lt t.lt l⟩

theorem self_edge : Edge B a (a+1) H := ⟨v'.link,fun ⦃_⦄ b => v'.cap b⟩

theorem high_child (o : Ordered A) (h : Child B (a+1) b) :
    TallAt B (a+1) (renew a (a+1) H) b := by
  have l := h.path.lt
  have w := v'.closed (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_of_lt v'.left)) h.path
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have l' : a < j := by omega
  have u : j ≤ x := by omega
  have e : Child A a j := by
    refine ⟨(v'.high.1.earlier o l' u).path,?_⟩
    intro i t c
    exact h.last (Nat.succ_lt_succ t) (v'.carry t u c)
  obtain ⟨k,p,b'⟩ := (v'.high.1.earlier o l' u).of_child o e (.inl rfl)
  have y : B (k.map (μ)) (a+1) (j+1) := by
    rcases u.eq_or_lt with eq|eq
    · subst j
      obtain ⟨_,_,_,_,c⟩ := v'.ending
      rw [← push_at a 1]
      by_contra z
      obtain ⟨rfl,t⟩ := c.lost v'.left le_rfl p z
      rcases t with ⟨_,_,w,_,_⟩|⟨_,q,n⟩
      · exact b'.not_ge (v'.cap w)
      rcases c.place with r|⟨_,_,r,t⟩
      · rw [q,n,push_at] at r;omega
      exact b'.not_ge (((Addr.lip_le _ _).trans_eq r.symm).trans (v'.cap t))
    have t := v'.slide.carry eq p
    rwa [push_at,push_right l'.le] at t
  refine ⟨_,_,y,?_,.inl rfl⟩
  rw [renew_map (Table.valid v'.link) (le v'.link) (Nat.le_succ _),show a.succ-a = 1 by omega]
  exact shiftMono _ _ b'

theorem image_miss (l : a ≤ i) (w : j ≤ x) (e : A k i j)
    (n : ¬B (k.map (μ)) (μ i) (j+1)) :
    j = x ∧ ∃ y L z, Ending A B a x k y L z ∧
      ((k.q = a ∧ k.deg = 0 ∧ B k a (a+1) ∧ L = k ∧ k < k.map (μ)) ∨
        (i = a ∧ y = a ∧ z = a)) := by
  rcases w.eq_or_lt with eq|eq
  · subst j
    obtain ⟨K,y,L,z,c⟩ := v'.ending
    obtain ⟨rfl,b⟩ := c.lost v'.left l e n
    exact ⟨rfl,y,L,z,c,b⟩
  have t := v'.slide.carry eq e
  rw [push_right (l.trans (lt e).le)] at t
  exact (n t).elim

theorem old_image (l : a ≤ i) (u : j ≤ x) (b : B k (i+1) (j+1))
    (r : Round (μ) k K) : A K i j := by
  have iv : i < j := Nat.lt_of_succ_lt_succ (lt b)
  have y := l.trans_lt iv
  suffices ∃ Y : Table, Slide A Y a 1 (j+1) ∧ Y k (i+1) (j+1) by
    obtain ⟨Y,m,t⟩ := this
    rw [← push_right l,← push_right y.le] at t
    exact (m.project (Nat.lt_succ_self _) iv (Group.last m.strict i) r t).2
  rcases u.eq_or_lt with e|e
  · subst j
    obtain ⟨_,_,_,_,c⟩ := v'.ending
    obtain ⟨Y,m,f⟩ := c.info
    exact ⟨Y,m,f.trim.right (Nat.lt_succ_of_le l) b⟩
  exact ⟨B,v'.slide.restrict e,b⟩

theorem old_map (l : a ≤ i) (u : j ≤ x) (b : B (K.map (μ)) (i+1) (j+1)) :
    A K i j := v'.old_image l u b (.same (pushMono _ _) ((Addr.map_valid
      (pushMono _ _)).mp (Table.valid b)))
end Division

end Table

end OmegaY.Normalization.Scale
