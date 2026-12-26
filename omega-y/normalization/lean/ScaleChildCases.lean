import ScaleCarry

/-!
Three ways to provide the auxiliary child. Either the retained branch continues, its front is available, or a later direct child takes its place.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B S F X D Y T V W Z : Table} {a x m n i j y c r s t b : Nat}
  {K L J M : Addr} {u : Gate A} {p : Plan u}
open OneY.Normalization (push pull push_strict pull_push)

namespace Plan
variable (p : Plan u)

theorem child_link (e : Division A B c L j) (ca : c < u.a) (l : u.last ≤ j)
    (w : u.X M u.a u.anchor) :
    B (M.map (push c 1)) (u.a+1) (p.b+1) := by
  have t := p.child.height u.clash.ordered p.through.le w
  have z := (u.start (Nat.lt_succ_of_lt p.path.lt)).mpr t
  have v := e.slide.carry (Nat.lt_of_lt_of_le p.path.lt l) z
  rwa [push_right (Nat.le_of_lt ca),push_right (Nat.le_trans (Nat.le_of_lt ca)
    (Nat.le_of_lt p.base))] at v

theorem copied (e : Division A B c L j) (ca : c < u.a) (l : u.last ≤ j)
    (g : Extended u X T) (v : ShiftCover X Z c 1)
    (f : Same u.X X (u.a+1)) (w : X.n = u.last+1)
    (h : Available B Z (p.b+1) (u.last+1)) : Sample B T c := by
  have b := p.base
  have t := p.path.lt
  obtain ⟨V,cr,sm,z,n,m⟩ := Sample.extra h (show c+1 < p.b+1 by omega)
    (e.path (by omega) (by omega))
  refine ⟨V,cr,sm,g.cover ca f (v.enlarge z (by omega) (by omega)) ?_ ?_⟩
  · rw [n,h.length,w];omega
  · intro M l'
    have v' := m (by omega : u.a+1 < p.b+1) (p.child_link e ca l l')
    rw [h.length,← w] at v'
    exact v'

theorem continued (e : Division A B c L j) (ca : c < u.a) (l : u.last ≤ j)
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

theorem decreased (e : Division A B c L j) (ca : c < u.a) (l : u.last ≤ j)
    (h : p.Seam) (g : Extended u p.old.down T) : Sample B T c := by
  have t := p.path.lt
  have b := p.base
  obtain ⟨M,i,y,w,v⟩ := e.after_down (by omega : c < p.b) t l
    u.source p.old (p.lower h).2.path
  have u' := e.size
  exact p.copied e ca l g w (p.old.down_same.symm.restrict
    (Nat.lt_trans b t)) p.old.down_n
    (Available.less rfl (by rw [take_n,e.width];omega) (e.valid.take _) y v)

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

theorem ShiftCover.take (h : ShiftCover Y V c 1) (s : Same X Y X.n)
    (w : X.n ≤ Y.n) (l : c < X.n) : ShiftCover X V c 1 :=
  ⟨h.first.source (s.restrict l),
    fun z => h.inc.bound (Nat.lt_of_lt_of_le z w),fun t _ => push_strict _ _ t,
    fun ⦃_ _ _⦄ z b => h.inc.apply ((s z).mp b)⟩

theorem Extended.next_sample (g : Extended u u.X T) (ca : c < u.a)
    (pre : Same u.X Y u.X.n) (y : Y.n = u.X.n+1)
    (h : ShiftCover Y V c 1) (v : Available B V (c+1) (u.last+1+1))
    (q : ∀ {M}, u.X M u.a u.anchor → Y M u.a u.X.n) :
    Sample B T c := by
  have w : u.X.n = u.last+1 := u.clash.width
  have t := g.size
  refine ⟨V,v.credit,v.common.restrict v.path.lt,
    g.cover ca (Same.refl _ _) (h.take pre (by omega) (by omega)) (by rw [v.length];omega) ?_⟩
  intro k z
  have e := h.inc.apply (q z)
  change V _ (push c 1 _) (push c 1 _) at e
  rwa [push_right (Nat.le_of_lt ca),push_right (by omega : c ≤ u.X.n)] at e

namespace Plan
variable (p : Plan u)
include p

theorem new_child (e : Division A B c L j) (ca : c < u.a) (l : u.last ≤ j)
    (h : A u.H u.a (u.last+1)) (g : Extended u u.X T) :
    Sample B T c := by
  have t := Nat.lt_trans p.base p.hit.lt
  have b : u.last < j := Nat.lt_of_le_of_ne l (by
    rintro rfl
    exact e.high.skip u.valid ca (Nat.le_of_lt t) (touch h))
  let Y := A.take (u.last+1+1)
  have w : u.X.n = u.last+1 := u.clash.width
  have z : Y.n = u.X.n+1 := by
    have := bound h
    unfold Y;rw [take_n];omega
  have pre : Same u.X Y u.X.n := by
    rw [w]
    exact u.start.symm.trans ((take_same _ _).symm.restrict (Nat.le_succ _))
  have active : Y u.H u.a (u.last+1) := take_bit.mpr ⟨Nat.lt_succ_self _,h⟩
  have y : ∀ {M}, u.X M u.a u.anchor → Y M u.a (u.last+1) := by
    intro M v
    exact Table.lower active ((pre.loc (by omega : u.a < u.X.n)).mp (loc v)) (u.child_low v).le
  rcases Nat.eq_or_lt_of_le b with r|r
  case inr =>
    obtain ⟨V,s',v⟩ := e.before (by omega : c < u.last+1) r
    exact g.next_sample ca pre z s' v (by rw [w];exact y)
  subst j
  rcases split_last Y (u.last+1) with a|⟨M,i,b⟩
  · exact False.elim (a active)
  have y' : ∀ {M}, u.X M u.a u.anchor → b.down M u.a (u.last+1) :=
    fun v => b.minus (y v) active (u.child_low v)
  obtain ⟨_,a'⟩ := u.clash.root p.active
  have v := touch (y' a')
  have tc := (u.valid.interval e.high.1.path ca (by omega)).change
    (b.down_same.trans ((take_same _ _).restrict (Nat.le_succ _))) (by omega)
  obtain ⟨V,h',v'⟩ := e.behind b (tc.trans v)
  exact g.next_sample ca (pre.trans (b.down_same.symm.restrict (by omega)))
    (by rw [b.down_n,w]) h' v' (by rw [w];exact y')

end Plan

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.continued
#print axioms OmegaY.Normalization.Scale.Table.Plan.decreased
#print axioms OmegaY.Normalization.Scale.Table.Plan.new_child
