import Sample
import MoveLower

/-! # Obtaining the extra child from the first column of a repeated branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V W : Table} {u : Gate A} {p : Plan u} {c L s j a K r k q x : Nat} {F X Y T Z : Table}

namespace Plan
variable (p : Plan u)

theorem child_link (e : Division A B c L s j) (ca : c < u.a) (l : u.last ≤ j)
    (w : u.X k q u.a u.anchor) :
    B k (push c 1 q) (u.a+1) (p.b+1) := by
  have t := p.child.height u.clash.ordered p.through.le w
  have z := (u.start (Nat.lt_succ_of_lt p.path.lt)).mpr t
  have v := (shift_image e.slide (Nat.lt_of_lt_of_le p.path.lt l)).mpr z
  rwa [push_right _ (Nat.le_of_lt ca),push_right _ (Nat.le_trans (Nat.le_of_lt ca)
    (Nat.le_of_lt p.base))] at v

theorem copied (e : Division A B c L s j) (ca : c < u.a) (l : u.last ≤ j)
    (g : Extended u X T) (v : ShiftCover X Z c 1)
    (f : Same u.X X (u.a+1)) (w : X.n = u.last+1)
    (h : Available B Z (p.b+1) (u.last+1)) : Sample B T c := by
  have b := p.base
  have t := p.path.lt
  obtain ⟨V,cr,sm,z,n,m⟩ := Sample.extra h (show c+1 < p.b+1 by omega)
    (e.path (by omega) (by omega))
  refine ⟨V,cr,sm,g.cover ca f (v.enlarge z (by omega) (by omega)) ?_ ?_⟩
  · rw [n,h.length,w];omega
  · intro k q l'
    have v' := m (by omega : u.a+1 < p.b+1) (p.child_link e ca l l')
    rw [h.length,← w] at v'
    exact v'

theorem continued (e : Division A B c L s j) (ca : c < u.a) (l : u.last ≤ j)
    (h : p.More) (g : Extended u u.X T) :
    Sample B T c := by
  have t := p.path.lt
  have b := p.base
  have z : u.last < j := Nat.lt_of_le_of_ne l (by
    rintro rfl
    exact e.high.skip u.valid (by omega : c < p.b) (by omega) h)
  have w := e.move (show c ≤ u.last by omega) z
  have src : A.take (u.last+1) = u.X := u.source
  rw [src] at w
  have v := e.carry (by omega : c < p.b) l p.hit
  exact p.copied e ca l g w (Same.refl _ _) u.clash.width
    (Available.more e.valid rfl (v.change (take_same _ _) (Nat.lt_succ_self _))
      (e.carry (by omega : c < p.b) z h))

theorem decreased (e : Division A B c L s j) (ca : c < u.a) (l : u.last ≤ j)
    (h : p.Seam) (g : Extended u p.old.down T) : Sample B T c := by
  have t := p.path.lt
  have b := p.base
  obtain ⟨k,q,i,y,w,v⟩ := e.after_down (by omega : c < p.b) t l
    u.source p.old (p.lower h).2.path
  have u' := e.size
  exact p.copied e ca l g w (p.old.down_same.symm.restrict
    (Nat.lt_trans b t)) p.old.down_n
    (Available.less rfl (by rw [take_n,e.width];omega) (e.valid.trim _) y v)

end Plan

theorem Extended.build (u : Gate A) (s : Same X u.X (u.a+1)) (w : u.a < X.n) :
    ∃ T, Extended u X T :=
  Paste.build (s.trans twig.same.symm) w (show u.a+1 ≤ u.childTable.n from Nat.le_succ _)

theorem Extended.old {u : Gate A} : ∃ T, Extended u u.X T :=
  Extended.build u (Same.refl _ _) (by
    rw [u.clash.width];have := u.cut;omega)

theorem Extended.lower {u : Gate A} (p : Plan u) :
    ∃ T, Extended u p.old.down T :=
  Extended.build u (p.old.down_same.restrict (Nat.lt_trans p.base p.path.lt))
    (by rw [p.old.down_n];exact Nat.lt_succ_of_lt (Nat.lt_trans p.base p.path.lt))

end OneY.Normalization.Table
