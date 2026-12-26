import ScaleMiddle

/-!
Faces at the projected peak. A gap there would force a strictly lower old top in the presence of a strictly higher original edge.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e : Nat}
  {K J H P k L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {w : Gate A} {plan : Plan w}
namespace Assembly
variable (h : Assembly plan S F B c) (v' : Shortest A w.a w.m w.last)
  (f : Mark A d i J) (l : i ≤ w.a) (p' : Touch B i w.x)
include h v' f l p'
local notation "μ" => push w.a w.d
theorem face_last (b : B k d w.x) (n : ¬B k i w.x) :
    LastIn B i w.x ∧ ∀ ⦃K' y'⦄, Peak B w.x K' y' → y' ≤ d := by
  have y := h.segment v'
  have c := f.parent.change h.pre (Nat.lt_of_le_of_lt l w.cut)
  have z : plan.y ≤ d := by
    apply c.face_end y.peak p' b n _ h.valid
    intro t t' b' g
    by_cases s : B k i t
    · exact .inr s
    exact .inl ((h.before_cut v' f l t' b').face g s).1
  have u := Nat.lt_of_le_of_lt z f.parent.path.lt
  have e := Nat.lt_of_lt_of_le f.parent.path.lt l
  have a' := Nat.lt_of_le_of_lt plan.top.root_le (Nat.lt_of_lt_of_le u l)
  have g : Slide B A w.a w.d (w.x+1) := (plan.exact_shift a' (fun e => by have := e.1.1;omega) (fun w' => by omega)).source h.block
  have z' : Touch A i (μ w.x) := by
    rw [push_right (Nat.le_of_lt w.cut)]
    exact h.old_path l p'
  have t := f.face z' (g.left_bit (Nat.lt_succ_self _) e b)
    (fun t => n (g.left_ref w.cut (Nat.lt_succ_self _) l (Nat.lt_of_le_of_lt (le b) e)
      w.offset t))
  rw [push_right (Nat.le_of_lt w.cut)] at z' t
  exact ⟨h.left_stop l z' t.1 u,fun ⦃_ _⦄ a => (a.unique y.peak).2.le.trans z⟩

theorem last_gap (b : A (P.tip d 0) d i) (e : i ≤ plan.y)
    (r : P.tip d 0 < plan.K) (t : plan.K < P.tip i 0) : False := by
  have y := h.segment v'
  have z := f.parent.path.lt.trans_le l
  have point : Loc A plan.y plan.K :=
    (plan.prev.loc plan.top.left).mp (loc plan.top.bit)
  have n := f.parent.not_equal w.valid b e point r t
  have u := f.parent.interval_loc w.valid b e point r.le t
  have q := plan.slice.image le_rfl (plan.top.edge_iff.mpr
    ⟨(plan.prev.loc plan.top.left).mpr u,r⟩)
  have m := map_left (d:=w.d) (Table.valid b) (show (P.tip d 0).size ≤ w.a from z)
  rw [m] at q
  obtain ⟨k,g⟩ := (touch ((w.start (Nat.lt_succ_self _)).mpr q)).edge
  have v := plan.slice.upper le_rfl ((w.start (Nat.lt_succ_self _)).mp g.bit)
  rw [← plan.slice.fx] at v
  have k' := ((plan.slice.ceil.peak (.push w.cut _) plan.top).high v).1
  have b' : i ≤ μ plan.y := e.trans (by unfold push;split <;> omega)
  have d' := f.old b b' (h.old_path l p') g (g.high ((w.start (Nat.lt_succ_self _)).mpr q))
    (k'.trans_lt (upper_gap (Table.valid plan.top.bit) (f.zero b).valid l t))
  obtain ⟨_,a'⟩ := (d'.2.1 n).2
  obtain ⟨_,_,o,p⟩ := y.ceiling
  exact ((map_up (pushMono w.a w.d) _).trans_lt (p (Table.valid b) r)).not_ge (a'.high o).1
end Assembly

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Assembly.last_gap
