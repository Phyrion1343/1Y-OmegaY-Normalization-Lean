import ScaleProjection

/-!
Numerical order in the two replicas after a mixed move.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push)
variable {A B C S T X : Table} {x y d e m : ℕ} {K : Addr}
theorem twice_shift (v : y < m) (l : m ≤ x) (d : Nat) :
    twice y (x-y) m d = push y (x+d-y) := by
  funext i
  change push m d (push y (x-y) i) = push y (x+d-y) i
  unfold push; split <;> split <;> omega

theorem Ordered.part (o : A.Ordered) (h : Same B A B.n) : Ordered B := by
  intro i j l k t u z v
  have e := bound z
  obtain ⟨b,r,a,f,p,q⟩ := o l u ((h e).mp z) (fun g => v ((h (l.trans e)).mpr g))
  exact ⟨b,r,a,f,(h (l.trans e)).mpr p,fun y => q ((h e).mp y)⟩

theorem Ins.ordered_down (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) (p : Peak S x K y)
    (u : T = p.down) : Ordered X := by
  subst T
  have w := z.cmp (a.down l p) (s.trans ((a.peak l p).down_same.symm.restrict
    (Nat.add_le_add_right l _))) (Same.refl _ (x+1)) (by omega)
  exact (t.down (a.peak l p)).part (w.restrict (by rw [z.width,p.down_n]))

theorem Ins.ordered_virt (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) {p : Peak S x K y} (v : m ≤ y)
    (u : Virtual p T) : Ordered X := by
  obtain ⟨W,w,ord⟩ := (a.peak l p).virtual_exists
  obtain ⟨V,r,b⟩ := a.inside_virtual l p w v
  have j := u.unique r
  subst V
  have wa : Same W A (m+d) :=
    (w.start.restrict (by omega)).trans ((a.peak l p).down_same.restrict (by omega))
  rw [z.unique b (s.trans wa.symm)]
  exact ord t

theorem Ins.ordered_first (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) {p : Peak S x K y} (v : y < m)
    (u : Same T p.down (x+1)) (b : Slide B T y (x-y) (x+e+1))
    (w : T.n = x+e+(x-y)+1) (o : Ordered B) (pair : Same S B m) : Ordered X := by
  have j := z.cmp (a.down l p) (s.trans ((a.peak l p).down_same.symm.restrict
    (Nat.add_le_add_right l _))) u (by omega)
  have c : Span B X (twice y (x-y) m d) (x+e+1) :=
    Span.join b z.slide (by
      intro i t'
      unfold push;split <;> omega)
  rw [twice_shift v l] at c
  exact o.slide c (by omega) (by rw [z.width];omega) (t.down (a.peak l p))
    (j.symm.restrict (by omega)) ((((a.peak l p).down_same.restrict (by omega)).trans
    (a.same.restrict v)).trans (pair.restrict v))

theorem ordered_second (r : Rebase A X (twice y (x-y) m d) m)
    (l : m ≤ x) (v : y < m) (h : Ordered A) (u : Ordered C) (s : Same X C (x+1+d)) :
    A.n = x+e+1 → Same C A (y+1) → Ordered X := by
  intro aw ca
  rw [twice_shift v l] at r
  have a := r.packed
  rw [aw] at a
  exact h.slide a (by omega) (by rw [r.width,aw,push_right (by omega : y ≤ x+e+1)];omega)
    u (s.symm.restrict (by omega)) ca

theorem Ins.ordered_short (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) (u : T = S.take x) : Ordered X := by
  subst T
  exact t.part ((z.cmp a s (take_same _ _) l).restrict (by rw [z.width,take_n];omega))

namespace Scene
variable {P Q : Scene d e} {f : (ℕ → ℕ)}

structure Proper (P : Scene d e) : Prop where
  left : Ordered P.A
  right : Ordered P.B

theorem Proper.core (t : Proper P) : Ordered P.S := P.left.ordered t.left

theorem Proper.move (t : Proper P) (h : Move P Q f) : Proper Q := by
  have hm := h.maps.at_m
  cases h with
  | here eq a b mov =>
    have s : Q.m = P.m := congrArg Nat.succ eq
    have ql : Ins Q.S Q.A P.m d := s ▸ Q.left
    have qr : Ins Q.S Q.B P.m e := s ▸ Q.right
    cases mov with
    | shorter _ l m =>
      exact ⟨P.left.ordered_short ql t.left a l m,P.right.ordered_short qr t.right b l m⟩
    | seam _ l p m =>
      exact ⟨P.left.ordered_down ql t.left a l p m,P.right.ordered_down qr t.right b l p m⟩
    | kept _ l p u z =>
      rcases z with ⟨v,w⟩|⟨v,h,w⟩
      · exact ⟨P.left.ordered_virt ql t.left a l v w,P.right.ordered_virt qr t.right b l v w⟩
      · exact ⟨P.left.ordered_first ql t.left a l v u h w t.right P.right.same.symm,
          P.right.ordered_first qr t.right b l v u h w t.right P.right.same.symm⟩
  | @there x k y w l p v eq _ a b c =>
    obtain ⟨V,r,g,u⟩ := c
    have s := g.cmp (P.left.down l p) (u.trans ((P.left.peak l p).down_same.symm.restrict
      (Nat.add_le_add_right l _))) r.start (by omega)
    have z : x+1+d ≤ Q.m := by rw [← hm,twice_cut v];omega
    have j := t.left.down (P.left.peak l p)
    have w₀ : Same (P.left.peak l p).down P.A (y+1) :=
      (P.left.peak l p).down_same.restrict (by omega)
    exact ⟨ordered_second (e:=d) a l v t.left j ((Q.left.same.restrict z).trans s)
      (by rw [P.left.width,w];omega) w₀,
      ordered_second (e:=e) b l v t.right j ((Q.right.same.restrict z).trans s)
        (by rw [P.right.width,w];omega) (w₀.trans ((P.left.pair P.right).restrict v))⟩

theorem Proper.walk (t : Proper P) (h : Walk P Q f) : Proper Q := by
  induction h with
  | refl => exact t
  | step _ e ih => exact ih.move e

end Scene

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Proper.walk
