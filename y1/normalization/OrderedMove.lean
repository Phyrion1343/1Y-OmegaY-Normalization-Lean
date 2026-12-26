import OrderedSlide
import Scene

/-! # Preserving numerical column order through mixed copies -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S T X : Table} {x y d e K g m : Nat}

theorem twice_shift (v : y < m) (l : m ≤ x) (d : Nat) :
    twice y (x-y) m d = Stretch.shift y (x+d-y) := by
  apply Stretch.ext_up
  intro i
  change push m d (push y (x-y) i) = push y (x+d-y) i
  unfold push; split <;> split <;> omega

theorem Ins.ordered (a : Ins S A m d) (h : Ordered A) : Ordered S := by
  intro j t l k q i e z v
  let f := Stretch.shift m d
  obtain ⟨b,r,s,ib,bj,u,w⟩ := h (f.strict l) (f.strict e) (a.rel.mpr z) (fun g => v (a.rel.mp g))
  have rb : f (f.dn b) = b := a.free.undo u
  have rs : f (f.dn s) = s := a.free.undo (root u)
  refine ⟨f.dn b,r,f.dn s,f.follows ib,?_,a.rel.mp ?_,?_⟩
  · rw [← rb] at bj
    exact Nat.lt_of_not_ge (fun l => Nat.not_le.mpr bj (f.mono l))
  · change A r (f (f.dn s)) (f (f.dn b)) (f j)
    rw [rb,rs];exact u
  · intro z'
    apply w
    rw [← rb,← rs]
    exact a.rel.mpr z'

theorem Ins.ordered_down (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) (p : Peak S x K g y)
    (u : T = p.down) : Ordered X := by
  subst T
  have w := z.cmp (a.down l p) (s.trans ((a.peak l p).down_same.symm.restrict
    (Nat.add_le_add_right l _))) (Same.refl _ (x+1)) (by omega)
  exact (t.down (a.peak l p)).part (w.restrict (by rw [z.width,p.down_n]))

theorem Ins.ordered_virt (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) {p : Peak S x K g y} (v : m ≤ y)
    (u : Virtual p T) : Ordered X := by
  obtain ⟨W,w⟩ := (a.peak l p).virtual_exists
  obtain ⟨V,r,b⟩ := a.inside_virtual l p w v
  have j := u.unique r
  subst V
  have wa : Same W A (m+d) :=
    (w.start.restrict (by omega)).trans ((a.peak l p).down_same.restrict (by omega))
  rw [z.unique b (s.trans wa.symm)]
  exact t.virt w

theorem Ins.ordered_first (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) {p : Peak S x K g y} (v : y < m)
    (u : Same T p.down (x+1)) (b : Slide B T y (x-y) (x+e+1))
    (w : T.n = x+e+(x-y)+1) (o : Ordered B) : Ordered X := by
  have j := z.cmp (a.down l p) (s.trans ((a.peak l p).down_same.symm.restrict
    (Nat.add_le_add_right l _))) u (by omega)
  have c : Packed B X (twice y (x-y) m d) (x+e+1) :=
    Packed.comp b z.slide (by
      intro i t'
      change push y (x-y) i < T.n
      unfold push;split <;> omega)
  rw [twice_shift v l] at c
  exact o.slide c (by rw [z.width];omega) (t.down (a.peak l p)) (j.restrict (by omega))

theorem ordered_second (r : Rebase A X (twice y (x-y) m d) m)
    (l : m ≤ x) (v : y < m) (h : Ordered A) (u : Ordered C) (s : Same X C (x+1+d)) :
    Ordered X := by
  have w := r.size
  rw [twice_shift v l] at r
  apply h.slide r.packed _ u (s.restrict (by omega))
  exact r.width.trans (push_right _ (by omega))

theorem Ins.ordered_short (a : Ins S A m d) (z : Ins T X m d) (t : Ordered A)
    (s : Same X A (m+d)) (l : m ≤ x) (u : T = S.take x) : Ordered X := by
  subst T
  exact t.part ((z.cmp a s (take_same _ _) l).restrict (by rw [z.width,take_n];omega))

namespace Scene
variable {P Q : Scene d e} {f : Stretch}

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
      · exact ⟨P.left.ordered_first ql t.left a l v u h w t.right,
          P.right.ordered_first qr t.right b l v u h w t.right⟩
  | @there x k q y w l p v eq _ a b c =>
    obtain ⟨V,r,g,u⟩ := c
    have s := g.cmp (P.left.down l p) (u.trans ((P.left.peak l p).down_same.symm.restrict
      (Nat.add_le_add_right l _))) r.start (by omega)
    have z : x+1+d ≤ Q.m := by rw [← hm,twice_cut v];omega
    have j := t.left.down (P.left.peak l p)
    exact ⟨ordered_second a l v t.left j ((Q.left.same.restrict z).trans s),
      ordered_second b l v t.right j ((Q.right.same.restrict z).trans s)⟩

theorem Proper.walk (t : Proper P) (h : Walk P Q f) : Proper Q := by
  induction h with
  | refl => exact t
  | step _ e ih => exact ih.move e

end Scene

end OneY.Normalization.Table
