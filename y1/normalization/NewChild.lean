import Sample
import MoveLower

/-! # Using a later direct child after the old branch ends -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V W : Table} {u : Gate A} {p : Plan u} {c L s j a K r k q x : Nat} {F X Y T Z : Table}

theorem ShiftCover.take (h : ShiftCover Y V c 1) (s : Same X Y X.n)
    (w : X.n ≤ Y.n) (l : c < X.n) : ShiftCover X V c 1 :=
  ⟨h.first.congr (s.symm.restrict l),
    fun z => h.inc.bound (Nat.lt_of_lt_of_le z w),fun t _ => push_strict _ _ t,
    fun ⦃_ _ _ _⦄ z b => h.inc.apply ((s z).mp b)⟩

theorem Extended.next_sample (g : Extended u u.X T) (ca : c < u.a)
    (pre : Same u.X Y u.X.n) (y : Y.n = u.X.n+1)
    (h : ShiftCover Y V c 1) (v : Available B V (c+1) (u.last+1+1))
    (q : ∀ {k q}, u.X k q u.a u.anchor → Y k q u.a u.X.n) :
    Sample B T c := by
  have w : u.X.n = u.last+1 := u.clash.width
  have t := g.size
  refine ⟨V,v.credit,v.common.restrict v.path.lt,
    g.cover ca (Same.refl _ _) (h.take pre (by omega) (by omega)) (by rw [v.length];omega) ?_⟩
  intro k q' z
  have e := h.inc.apply (q z)
  change V _ _ (push c 1 _) (push c 1 _) at e
  rwa [push_right _ (Nat.le_of_lt ca),push_right _ (by omega : c ≤ u.X.n)] at e

namespace Plan
variable (p : Plan u)
include p

theorem new_child (e : Division A B c L s j) (ca : c < u.a) (l : u.last ≤ j)
    (h : A u.H u.g u.a (u.last+1)) (g : Extended u u.X T) :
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
  have active : Y u.H u.g u.a (u.last+1) := ⟨Nat.lt_succ_self _,h⟩
  have y : ∀ {k q}, u.X k q u.a u.anchor → Y k q u.a (u.last+1) := by
    intro k q v
    exact bit_below pre (by omega : u.a < u.X.n) v active ((u.child_low v).imp_right
      (fun a => ⟨a.1,Nat.le_of_lt a.2⟩))
  rcases Nat.eq_or_lt_of_le b with r|r
  case inr =>
    obtain ⟨V,s',v⟩ := e.before (by omega : c < u.last+1) r
    exact g.next_sample ca pre z s' v (by rw [w];exact y)
  subst j
  rcases split_last Y (u.last+1) with a|⟨k,q,i,b⟩
  · exact False.elim (a active)
  have y' : ∀ {k q}, u.X k q u.a u.anchor → b.down k q u.a (u.last+1) :=
    fun v => b.minus (y v) active (u.child_low v)
  obtain ⟨_,_,a'⟩ := u.clash.root p.active
  have v := touch (y' a')
  have tc := (u.valid.interval e.high.1.path ca (by omega)).change
    (b.down_same.trans ((take_same _ _).restrict (Nat.le_succ _))) (by omega)
  obtain ⟨V,h',v'⟩ := e.behind b (tc.trans v)
  exact g.next_sample ca (pre.trans (b.down_same.symm.restrict (by omega)))
    (by rw [b.down_n,w]) h' v' (by rw [w];exact y')

end Plan

end OneY.Normalization.Table
