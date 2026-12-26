import ScaleFront

/-!
Left endpoints and zero-degree rows before and after a division.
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

theorem Contains.before_tall (o : Ordered A) (z : Contains A a t) (l : i < a) :
    TallAt A i k t ↔ TallAt A i k a :=
  ⟨fun h => h.earlier o l z.le,fun h => h.trans z⟩

theorem Contains.before_path (o : Ordered A) (z : Contains A a t) (l : i < a) :
    Touch A i t ↔ Touch A i a :=
  ⟨fun h => o.interval h l z.le,fun h =>
    ((show Contains A i a from .inr h).trans z).to_touch (Nat.lt_of_lt_of_le l z.le)⟩
namespace Division
variable (v' : Division A B a H x)
include v'
theorem prefix_send (l : a < t) (w : t ≤ x) (b : i < a) (g : A k i t) :
    B k i (t+1) := by
  rcases w.eq_or_lt with rfl|h
  · rcases v'.front with ⟨Y,s,_,_,r⟩|⟨_,p,q⟩
    · exact r b.le g ((s.late (Nat.lt_succ_self _) l.le b).mpr g)
    obtain ⟨c,u⟩ := (p.before b).mp g
    exact (q.before b).mpr ⟨(v'.same (Nat.lt_succ_self _)).mpr c,u.trans (Addr.lip_le _ _)⟩
  exact (v'.slide.late h l.le b).mpr g

theorem prefix_old (l : a < t) (w : t ≤ x) (b : i < a) (g : B k i (t+1)) :
    A k i t ∨ (k.deg ≠ 0 ∧ A k i a ∧ B k a (t+1) ∧
      ∀ ⦃j⦄, j < a → A k j a → B k j (t+1)) := by
  rcases w.eq_or_lt with rfl|h
  · rcases v'.front with ⟨Y,s,_,r,_⟩|⟨K,p,q⟩
    · exact .inl ((s.late (Nat.lt_succ_self _) l.le b).mp (r b.le g))
    obtain ⟨c,u⟩ := (q.before b).mp g
    have r := (v'.same (Nat.lt_succ_self _)).mp c
    rcases le_or_gt k K with e|e
    · exact .inl ((p.before b).mpr ⟨r,e⟩)
    exact .inr ⟨prefix_lip (loc p.bit) (Table.valid g) (pos g) ((le g).trans_lt b) u e,r,
      Table.lower q.bit (Loc.of_bit (root c)) u,fun ⦃_⦄ j h =>
        (q.before j).mpr ⟨(v'.same (Nat.lt_succ_self _)).mpr h,u⟩⟩
  exact .inl ((v'.slide.late h l.le b).mp g)

theorem prefix_bit (l : a < t) (w : t ≤ x) (b : i < a) (d : k.deg = 0) :
    B k i (t+1) ↔ A k i t :=
  ⟨fun h => (v'.prefix_old l w b h).resolve_right (fun e => e.1 d),v'.prefix_send l w b⟩

theorem middle_send (l : a < t) (w : t ≤ x) (b : B k a (a+1)) (g : A k a t) :
    B k a (t+1) := by
  rcases w.eq_or_lt with rfl|h
  · rcases v'.front with ⟨Y,s,m,_,r⟩|⟨_,p,q⟩
    · exact r le_rfl g (s.center l (m (Nat.succ_lt_succ l) |>.mp b) g)
    exact Table.lower q.bit (loc b) ((p.high g).1.trans (Addr.lip_le _ _))
  exact Slide.center (v'.slide.restrict h) l b g

theorem middle_bit (l : a < t) (w : t ≤ x) (r : k.q < a) (d : k.deg = 0)
    (h : B k a (t+1)) : A k a t := by
  rcases w.eq_or_lt with rfl|u
  · rcases v'.front with ⟨Y,s,_,z,_⟩|⟨_,p,q⟩
    · exact s.at_center l (z le_rfl h) r
    exact Table.lower p.bit ((v'.same.loc (Nat.lt_succ_self _)).mp (loc h))
      (le_of_not_gt (fun y => prefix_lip (loc p.bit) (Table.valid h) (pos h) r (q.high h).1 y d))
  exact Slide.at_center (v'.slide.restrict u) l h r
end Division

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.prefix_old
