import ScaleAvoid

/-!
The capped last column can change a prefix bit only at the lifted positive lip.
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

theorem Slide.center (s' : Slide A B a 1 (t+1)) (l : a < t)
    (v : B k a (a+1)) (u : A k a t) : B k a (t+1) := by
  have h := Group.pushPull a 1 a
  rw [pull_before le_rfl] at h
  rw [← push_right l.le]
  apply (s'.member (Nat.lt_succ_self _) l h).mpr
  rw [push_at]
  exact ⟨.inr v,_,u,map_up (pushMono _ _) _⟩

theorem Slide.at_center (s' : Slide A B a 1 (t+1)) (l : a < t)
    (v : B k a (t+1)) (q : k.q < a) : A k a t := by
  have h := Group.pushPull a 1 a
  rw [pull_before le_rfl] at h
  rw [← push_right l.le] at v
  obtain ⟨_,g,u,w⟩ := (s'.member (Nat.lt_succ_self _) l h).mp v
  have r : k.map (μ) = k := map_left (valid v) (by rw [Addr.size_eq (pos v)];exact q)

  have f : Loc A a k := by
    have y := s'.early (Nat.lt_succ_of_lt l) q (h:=k)
    rw [push_at] at y
    exact Loc.of_bit (y.mp (root (s'.middle (Nat.lt_succ_self _) l le_rfl (Nat.lt_succ_self _) v)))
  exact Table.lower u f ((shiftMono a 1).le_iff_le.mp (r.le.trans w))

theorem prefix_lip (v : Loc A a K) (w : k.Valid) (p : k ≠ .sky) (r : k.q < a)
    (e : k ≤ K.lip a) (g : K < k) : k.deg ≠ 0 := by
  rcases Addr.lip_cases (a:=a) (h:=K) with u|⟨P,n,h,j⟩
  · exact (g.not_ge (e.trans_eq u)).elim
  have b : k = K.lip a := e.eq_of_not_lt fun y =>
    g.asymm ((Addr.lt_tip w (by rw [Addr.size_eq p];exact r) (y.trans_eq j) _).trans_eq h.symm)
  intro d
  rw [b] at p d
  exact g.ne ((lip_zero v p d).symm.trans b.symm)

namespace Division
variable (v' : Division A B a H x)
include v'
theorem front :
    (∃ Y, Slide A Y a 1 (x+1) ∧ Same B Y (x+1) ∧
      (∀ ⦃k i⦄, i ≤ a → B k i (x+1) → Y k i (x+1)) ∧
      ∀ ⦃k i⦄, i ≤ a → A k i x → Y k i (x+1) → B k i (x+1)) ∨
    ∃ K, Peak A x K a ∧ Peak B (x+1) (K.lip a) a := by
  obtain ⟨Y,T,D,K,y,L,z,p,b,e,_,s,_,h⟩ := v'.data
  subst T
  have t := Nat.lt_succ_self (x+1)
  have p' := p.change (take_same _ _).symm (Nat.lt_succ_self _)
  have b' := b.change (take_same _ _).symm t
  have f := (s.finish h).change (take_same _ _).symm v'.left
  have c := s.cap_bound
  rcases f.shape with ⟨rfl,q⟩|⟨rfl,rfl,rfl,_⟩
  · left
    refine ⟨_,s.ceil.source (take_same _ _).symm,f.trim.pre,?_⟩
    have v : L ≤ K.map (μ) := by
      rcases q with rfl|⟨rfl,_⟩
      · exact le_refl _
      exact map_up (pushMono _ _) _
    have u : K ≤ L := by
      rcases q with rfl|⟨rfl,_⟩
      · exact map_up (pushMono _ _) _
      exact le_refl _

    constructor
    · intro k i _ g
      rcases lt_trichotomy i (μ y) with r|rfl|r
      · obtain ⟨j,o⟩ := (b'.before r).mp g
        exact (c.before r).mpr ⟨(f.trim.pre (lt b'.bit)).mp j,o.trans v⟩
      · exact Table.lower c.bit ((f.trim.pre.loc (lt b'.bit)).mp (loc g))
          ((b'.high g).1.trans v)
      exact (s.same_after r).mp ((take_same _ _ t).mpr g)
    intro k i _ j g
    have m := (p'.high j).1.trans u
    rcases lt_trichotomy i (μ y) with r|rfl|r
    · exact (b'.before r).mpr ⟨(f.trim.pre (lt b'.bit)).mpr
        ((c.before r).mp g).1,m⟩
    · exact Table.lower b'.bit ((f.trim.pre.loc (lt b'.bit)).mpr (loc g)) m
    exact (take_same _ _ t).mp ((s.same_after r).mpr g)
  exact .inr ⟨_,p',b'⟩
end Division

end Table

end OmegaY.Normalization.Scale
