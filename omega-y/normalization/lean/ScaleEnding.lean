import ScaleFinish

/-!
The last column of a high branch after dividing its initial column.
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

theorem Finish.change (h : Finish A X Y a x K y L z) (v : Same B X (x+1+1))
    (l : a < x) : Finish A B Y a x K y L z := by
  have q := Nat.lt_succ_self (x+1)
  have w := Nat.succ_lt_succ (Nat.lt_succ_of_lt l)
  have t : Trimmed B Y a x K y L z := by
    refine ⟨(v.restrict (Nat.le_succ _)).trans h.trim.pre,
      h.trim.top.change v q,(v.match_col q _).dom.trans h.trim.below,
      fun ⦃_ _⦄ i b => h.trim.right i ((v q).mp b),?_⟩
    intro g i b f u
    obtain ⟨s,d,e⟩ := h.trim.missing b f (fun z => u ((v q).mpr z))
    refine ⟨s,d,e.imp_left ?_⟩
    exact fun ⟨r,g,c,j⟩ => ⟨r,g,(v w).mpr c,j⟩
  refine ⟨t,?_,fun e g b => h.lower e g ((v w).mp b),
    h.early,fun e g b => h.special e g ((v w).mp b)⟩
  rcases h.shape with ⟨p,r|⟨e,d,g,b⟩⟩|⟨e,d,g,b⟩
  · exact .inl ⟨p,.inl r⟩
  · exact .inl ⟨p,.inr ⟨e,d,g,(v w).mpr b⟩⟩
  exact .inr ⟨e,d,g,(v w).mpr b⟩

structure Ending (A B : Table) (a x : Nat) (K : Addr) (y : Nat) (L : Addr) (z : Nat) : Prop where
  old : Peak A x K y
  info : ∃ Y, Slide A Y a 1 (x+1) ∧ Finish A B Y a x K y L z

theorem Division.ending (d' : Division A B a H x) : ∃ K y L z, Ending A B a x K y L z := by
  obtain ⟨Y,T,D,_,_,_,_,p,b,e,_,v,_,h⟩ := d'.data
  subst T
  exact ⟨_,_,_,_,p.change (take_same _ _).symm (Nat.lt_succ_self _),Y,
    v.ceil.source (take_same _ _).symm,(v.finish h).change (take_same _ _).symm d'.left⟩

namespace Ending
variable (h : Ending A B a x K y L z)
include h

theorem top : Peak B (x+1) L z := by
  obtain ⟨_,_,t⟩ := h.info;exact t.trim.top

theorem shape : (z = μ y ∧ (L = K.map (μ) ∨
      (L = K ∧ K.q = a ∧ K.deg = 0 ∧ B K a (a+1)))) ∨
    (y = a ∧ z = a ∧ L = K.lip a ∧ B L a (a+1)) := by
  obtain ⟨_,_,t⟩ := h.info;exact t.shape

theorem lower (e : K.q = a) (p : K.deg = 0) (b : B K a (a+1)) : L = K := by
  obtain ⟨_,_,t⟩ := h.info;exact t.lower e p b

theorem place : z = μ y ∨ (y = a ∧ z = a ∧ L = K.lip a ∧ B L a (a+1)) :=
  h.shape.imp_left And.left

theorem early (e : y = a) (b : z = a) (g : K.deg = 0) : ¬ Risk A (x+1) K := by
  obtain ⟨_,_,t⟩ := h.info;exact t.early e b g

theorem special (e : y = a) (g : K.deg = 0) (b : B K a (a+1)) :
    L = K ∧ (z = a ∨ Risk A (x+1) K) := by
  obtain ⟨_,_,t⟩ := h.info;exact t.special e g b

theorem le_row : K ≤ L := by
  rcases h.shape with ⟨_,rfl|v⟩|⟨_,_,e,_⟩
  · exact map_up (pushMono _ _) _
  · exact v.1.ge
  exact (Addr.lip_le _ _).trans_eq e.symm

theorem lost (l : a < x) (t : a ≤ i) (b : A k i x)
    (c : ¬B (k.map (μ)) (μ i) (x+1)) :
    k = K ∧ ((K.q = a ∧ K.deg = 0 ∧ B K a (a+1) ∧ L = K ∧ K < K.map (μ)) ∨
      (i = a ∧ y = a ∧ z = a)) := by
  obtain ⟨Y,v,f⟩ := h.info
  have m := v.carry (Nat.lt_succ_self _) b
  rw [push_right l.le] at m
  have il : a < μ i := by rw [push_right t];omega
  obtain ⟨r,_,d⟩ := f.trim.missing il m c
  have e := (Round.same v.strict (valid b)).unique r
  subst k
  exact ⟨rfl,d.imp_right fun u => ⟨v.strict.injective (u.1.trans (push_at _ _).symm),u.2⟩⟩

end Ending

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Ending.lost
