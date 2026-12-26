import Finish

/-! # Moving a component across a terminal correction -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

theorem Finish.change (h : Finish A X Y a x K r y s z) (v : Same B X (x+1+1))
    (l : a < x) : Finish A B Y a x K r y s z := by
  have u : Trimmed B Y (x+1) K s z :=
    ⟨(v.restrict (Nat.le_succ _)).trans h.trim.pre,
      h.trim.top.change v (Nat.lt_succ_self _),fun ⦃k q i⦄ =>
        (v (Nat.lt_succ_self _)).trans (h.trim.iff (k:=k) (i:=i) (q:=q))⟩
  refine ⟨u,h.row.imp_right ?_,fun e g => h.lower e ((v (by omega)).mp g),
    h.place.imp_right ?_,fun e g => h.special e ((v (by omega)).mp g)⟩
  · rintro ⟨t,j,g⟩;exact ⟨t,j,(v (by omega)).mpr g⟩
  rintro ⟨t,j,g,f,p⟩;exact ⟨t,j,g,(v (by omega)).mpr f,p⟩

structure Ending (A B : Table) (a x K r y s z : Nat) : Prop where
  old : Peak A x K r y
  info : ∃ Y, Slide A Y a 1 (x+1) ∧ Finish A B Y a x K r y s z

theorem Division.ending (d' : Division A B a H g x) : ∃ K r y s z, Ending A B a x K r y s z := by
  obtain ⟨Y,T,D,_,_,_,_,_,_,p,b,e,_,v,h⟩ := d'.data
  subst T
  obtain ⟨s',z',f⟩ := v.finish h
  exact ⟨_,_,_,_,_,p.change (take_same _ _).symm (Nat.lt_succ_self _),Y,
    v.ceil.congr (take_same _ _),f.change (take_same _ _).symm d'.left⟩

namespace Ending
variable (h : Ending A B a x K r y s z)
include h

theorem top : Peak B (x+1) K s z := by
  obtain ⟨_,_,t⟩ := h.info;exact t.trim.top

theorem row : s = push a 1 r ∨ (r = a ∧ s = a ∧ B K a a (a+1)) := by
  obtain ⟨_,_,t⟩ := h.info;exact t.row

theorem lower (e : r = a) (b : B K a a (a+1)) : s = a := by
  obtain ⟨_,_,t⟩ := h.info;exact t.lower e b

theorem place : z = push a 1 y ∨
    (y = a ∧ z = a ∧ r = s ∧ B K r a (a+1) ∧ ¬ Risk A (x+1) r K) := by
  obtain ⟨_,_,t⟩ := h.info;exact t.place

theorem special (e : y = a) (b : B K r a (a+1)) :
    s = r ∧ (z = a ∨ Risk A (x+1) r K) := by
  obtain ⟨_,_,t⟩ := h.info;exact t.special e b

theorem image (l : a < x) :
    B k (push a 1 q) (push a 1 i) (x+1) ↔
    A k q i x ∧ Under k (push a 1 q) (push a 1 i) K s z := by
  obtain ⟨Y,t,v⟩ := h.info
  have m := shift_image (k:=k) (q:=q) (i:=i) t (Nat.lt_succ_self _)
  rw [push_right _ (Nat.le_of_lt l)] at m
  rw [v.trim.iff,m]

theorem under (l : a < x) (b : B k q i (x+1)) :
    A k (pull a 1 q) (pull a 1 i) x := by
  obtain ⟨Y,t,v⟩ := h.info
  have c := (v.trim.iff.mp b).1
  rw [← push_right 1 (Nat.le_of_lt l)] at c
  exact t.under c (Nat.lt_succ_self _) (Stretch.shift_thin l 1 (lt c))

theorem lost (l : a < x) (b : A k q i x)
    (c : ¬B k (push a 1 q) (push a 1 i) (x+1)) :
    k = K ∧ q = r ∧ ((q = a ∧ s = a ∧ B k a a (a+1)) ∨
      (i = a ∧ y = a ∧ z = a ∧ B k q a (a+1) ∧ ¬Risk A (x+1) q k)) := by
  have n : ¬Under k (push a 1 q) (push a 1 i) K s z := fun e => c ((h.image l).mpr ⟨b,e⟩)
  have u := h.old.high b
  have v := h.row
  have w := h.place
  have t := le b
  have r' := h.old.root_le
  unfold Under push at n
  unfold push at v w
  obtain ⟨e,f⟩ : k = K ∧ q = r := by
    split at v <;> split at n <;> split at n <;> omega
  subst k;subst q
  refine ⟨rfl,rfl,?_⟩
  rcases v with u'|⟨a',s',b'⟩
  · have g : push a 1 i > z := by
      unfold push
      split at n <;> split at n <;> split at u' <;> split <;> omega
    have j := h.old.high b
    rcases h.place with l'|⟨e,j',_,c,f⟩
    · have p := (Stretch.shift a 1).mono (j.2.2 rfl rfl)
      change push a 1 i ≤ push a 1 y at p
      omega
    right
    unfold push at g
    exact ⟨by split at g <;> omega,e,j',c,f⟩
  exact .inl ⟨a',s',b'⟩

end Ending

end OneY.Normalization.Table
