import ScaleAtClone

/-!
An old zero-degree interval cannot acquire a new edge at either split endpoint.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1
namespace FixedMark
variable (w : FixedMark A B d i J a H x)
include w
theorem at_new (b : A (P.tip d 0) d i) (u : t ≤ x)
    (v : A (P.tip i 0) a t) : B (P.tip i 0) (a+1) (t+1) := by
  have d' := w.div
  have l := lt v
  have y : (P.tip i 0) ≤ (P.tip i 0).map (μ) := map_up (pushMono _ _) _
  by_cases h : B ((P.tip i 0).map (μ)) (μ a) (t+1)
  · rw [push_at] at h

    rcases w.left.eq_or_lt with e|e
    · subst i
      have z := w.above rfl
      have g := (w.prev.at_renew b).trans z.le
      exact Table.lower h (dest (Table.lower d'.link
        ((d'.same.loc (Nat.lt_succ_self _)).mpr (loc v)) g)) y
    have z := map_left (d:=1) (valid v) (show (P.tip i 0).size ≤ a from e)
    rwa [z] at h
  obtain ⟨rfl,j,L,z,e,g⟩ := d'.image_miss le_rfl u v h
  have n : j = a → z = a → False := fun j' z' =>
    w.end_not_top b (e.early j' z' rfl) ⟨_,e.old⟩
  obtain ⟨_,_,f,_,_⟩ := g.resolve_right (fun w => n w.2.1 w.2.2)
  obtain ⟨Y,p,q⟩ := e.info
  have m := p.carry (Nat.lt_succ_self _) v
  rw [push_at,push_right l.le] at m
  have m' := Table.lower m (dest ((q.trim.pre (Nat.succ_lt_succ l)).mp f)) y
  by_contra s
  rcases (q.trim.missing (Nat.lt_succ_self _) m' s).2.2 with w|w
  · exact lt_irrefl _ w.2.2.2.2
  exact n w.2.1 w.2.2

theorem at_cut (b : A (P.tip d 0) d i) (l : a < t) (u : t ≤ x)
    (v : B (P.tip d 0) a (t+1)) (z : ¬B (P.tip i 0) a (t+1))
    (m : ¬Edge A d i (P.tip d 0) ∨ TallAt B a (P.tip d 0) (t+1)) :
    Edge A a t (P.tip d 0) ∧ TallAt A a (P.tip d 0) t := by
  have h := w.div.support ⟨_,Nat.succ_le_succ l.le,v⟩
  have s := w.div.self_edge.high h
  have q := w.div.middle_bit (k:=P.tip d 0) l u w.lt_a rfl v
  refine ⟨w.prev.stuck w.ord w.left q (w.past l u) ?_,
    (w.div.high.1.earlier w.ord l u).lower_key s⟩
  intro f
  have g : P.tip d 0 < H := by
    refine s.lt_of_ne (fun e => ?_)
    rcases m with m|m
    · exact m (w.equality b e.symm)
    rw [e] at m
    exact w.div.no_high ⟨_,Nat.succ_le_succ l.le,m⟩
  have y : P.tip i 0 ≤ H := le_of_not_gt (w.avoids b g)
  exact z (w.div.middle_send l u (Table.lower w.div.link
    ((w.div.same.loc (Nat.lt_succ_self _)).mpr (loc f)) y) f)
end FixedMark

end Table

end OmegaY.Normalization.Scale
