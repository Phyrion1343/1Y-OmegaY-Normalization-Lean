import ScaleInsideMark

/-!
Invariance of all five conditions strictly inside a moved branch.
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
theorem inner_shield (o : Ordered A) (l : a ≤ d) (b : d < i) (w : i < x)
    (h : Shields A d i) : Shields B (d+1) (i+1) := by
  intro P t v y e
  have s := y.1.path.lt
  have u := v'.closed (by omega) (Nat.succ_le_succ w.le) y.1.path
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have g : a ≤ i := by omega
  have tx : t ≤ x := by omega
  obtain ⟨K,f,z⟩ := v'.before_peak (L:=P.tip (i+1) 0) o (by omega) tx (Nat.lt_succ_of_le g) e
  have p : ∃ Q, P = Addr.map (μ) Q := by
    cases K with
    | sky => contradiction
    | tip Q r k => exact ⟨_,(Addr.tip.inj z).1⟩
  obtain ⟨Q,rfl⟩ := p
  have a' : A (Q.tip d 0) d i := v'.slide.reflect w
    (by rw [push_right l,push_right g,Addr.map_tip,push_right l];exact v)
  have ok : (Q.tip i 0).Valid := by
    have z := Table.valid a'
    exact ⟨z.1,z.2.1.trans b.le,z.2.2⟩
  rw [← push_right g,← Addr.map_tip] at y e ⊢
  rw [push_right g] at y ⊢
  have j := v'.prev_end o (by omega : a < i) w.le ok y
  have q := h a' j (v'.old_top o (by omega) tx g (by simp) e)
  exact v'.carry_pass g tx q

theorem moved_mark (o : Ordered A) (l : a ≤ d) (w : i < x) (h : Mark A d i J) :
    Mark B (d+1) (i+1) (J.map (μ)) := by
  have b := h.parent.path.lt
  have v : a ≤ i := by omega
  have e : Contains A a d := o.between (.inr v'.high.1.path) l (by omega)
  have z := (v'.slide.static l (by omega) v'.valid v'.same e
    (Table.valid h.label.bit) (pos h.label.bit)).mpr h.quiet
  have g := (v'.slide.edge w).mpr h.label
  rw [push_right l] at z
  rw [push_right v,push_right l] at g
  refine ⟨(v'.branch o l w.le).mpr h.parent,?_,g,z,?_,?_,
    v'.faces o l b w.le h.face,v'.old_rows o l b w h.old,
    v'.inner_shield o l b w h.shield⟩
  · refine v'.slide.pair l b w (.one _ _) ?_ h.same
    intro eq k u
    subst d
    obtain ⟨_,t,y⟩ := (v'.high.1.earlier o b w.le).of_child o h.parent (.inl rfl)
    exact Table.lower t ((v'.same.loc (Nat.lt_succ_self _)).mp (loc u)) ((v'.cap u).trans y.le)
  · intro t
    rw [Addr.q_map (pos h.label.bit),← push_right l] at t
    exact Addr.deg_map.trans (h.proper ((pushMono _ _).injective t))
  intro t c f
  have s := c.path.lt
  have u := v'.closed (by omega) (Nat.succ_le_succ w.le) c.path
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have p := (v'.branch o v (by omega)).mp c
  have t' := (v'.leaf o (by omega) (by omega)).mp f
  have ok : (renew d i J).Valid := by
    rw [renew_map (Table.valid h.label.bit) h.label.le b.le]
    exact (Addr.map_valid (pushMono _ _)).mpr (Table.valid h.label.bit)
  have z' := v'.sends_tall o (by omega) (by omega) (h.grows p t') ok
  rwa [← push_renew,push_right l,push_right v] at z'
end Division

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.moved_mark
