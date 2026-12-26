import ScaleCross

/-!
The two lower bounds for a moved last column. A direct bound may use the pre-insertion root. The other case has the exposed endpoint at the old anchor.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
variable {p : Peak A x K y}
theorem Peak.persist (p : Peak A x K y) (v : A g i x) (e : ¬(i = y ∧ g = K)) :
    p.down g i x := by
  rcases lt_or_ge i y with l|l
  · exact (p.left_iff l).mpr ((branch p.bit l (p.high v).1).mp v)
  exact (p.right_iff l).mpr ⟨v,(p.high v).1.lt_of_ne fun c =>
    e ⟨le_antisymm ((p.high v).2 c) l,c⟩⟩

theorem Peak.lost (p : Peak A x K y) (v : A g i x) (e : ¬ p.down g i x) :
    i = y ∧ g = K := Classical.byContradiction fun w => e (p.persist v w)

theorem Ordered.slide (o : Ordered A) (s : Slide A D a d (x+1)) (l : a ≤ x)
    (w : D.n = x+d+1) (u : Ordered X) (q : Same X D (a+d+1)) (z : Same X A (a+1)) :
    Ordered D := by
  have r : Anchor A X a d := Anchor.basic u z.symm (by
    intro h i t
    exact (s.late (Nat.lt_succ_of_le l) le_rfl t).symm.trans (q (Nat.lt_succ_self _)).symm)
  obtain ⟨C,_,h,v,y⟩ := r.extend l
  exact (y o u).transfer (w.symm ▸ slide_same s v l (q.symm.trans h.symm))

namespace Slice

def Hit (X : Table) (a d x : ℕ) (K : Addr) (y : ℕ) :=
  X (K.map (push a d)) (push a d y) (x+d) ∨
    (K.q = a ∧ K.deg = 0 ∧ X K a (a+d) ∧ X K (push a d y) (x+d))

theorem hit_of_round (s : Slice p X D Y a d) (b : X g (μ y) (x+d))
    (r : Round (μ) g K) : Hit X a d x K y := by
  by_cases e : g = K.map (μ)
  · exact .inl (e ▸ b)
  obtain ⟨k,v,t⟩ := s.inserted b r e
  exact .inr ⟨k,(r.new e).2,v,t⟩

theorem hit (s : Slice p X D Y a d) (z : y = a → ¬ X (K.lip a) a (a+d)) :
    Hit X a d x K y := by
  obtain ⟨h,v,k⟩ := s.ordinary z
  exact s.hit_of_round v k

theorem classify (s : Slice p X D Y a d) :
    Hit X a d x K y ∨ (y = a ∧ X (K.lip a) a (a+d) ∧ X (K.lip a) a (x+d) ∧
      ∀ g, X g (a+d) (x+d) ↔ D g (a+d) (x+d)) := by
  by_cases z : y = a ∧ X (K.lip a) a (a+d)
  · obtain ⟨rfl,t⟩ := z
    rcases s.cross_or_round t with w|⟨g,v,r⟩
    · exact .inr ⟨rfl,t,w⟩
    rw [← push_at] at v
    exact .inl (s.hit_of_round v r)
  exact .inl (s.hit fun e b => z ⟨e,b⟩)

theorem down_above (s : Slice p X D Y a d) (u : Peak X (x+d) L z)
    (l : Short D (x+d) u.down (x+d) (x+d)) : Slice p u.down D Y a d := by
  have ax : a+1 ≤ x+d := s.cut.trans_le (Nat.le_add_right _ _)
  exact ⟨s.left,u.down_n,s.cut,s.pos,(u.down_same.restrict ax).trans s.pre,
    s.floor,s.ceil,s.start.trans u.down_same.symm,u.down_same.trans s.end',l,
    u.lt_down.1.trans s.below,s.ordered.down u,s.filled.same (u.down_same.restrict s.anchor)⟩

theorem floor_ordered (s : Slice p X D Y a d) (o : Ordered A) (w : D.n = x+d+1) : Ordered D :=
  (o.down p).slide s.floor s.cut.le w s.ordered (s.start.symm.restrict s.anchor)
    (s.pre.trans (p.down_same.symm.restrict s.cut))

theorem step_or_equal (s : Slice p X D Y a d) (u : Peak X (x+d) L z)
    (o : Ordered A) (w : D.n = x+d+1) : u.down = D ∨ Slice p u.down D Y a d := by
  have m := u.no_between s.start (s.floor_ordered o w) s.above
  by_cases v : Match D (x+d) u.down (x+d) (x+d)
  · exact .inl ((s.start.trans u.down_same.symm).forced w u.down_n v).symm
  exact .inr (s.down_above u ⟨m,v⟩)

end Slice

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.classify
#print axioms OmegaY.Normalization.Scale.Table.Slice.step_or_equal
