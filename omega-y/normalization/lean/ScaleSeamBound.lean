import ScalePinned

/-!
A change of prefix can introduce intermediate addresses in a lowered column. The image of the old lowering is a subcolumn of the new one, which suffices for the strict bound.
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
theorem Rebase.down_subset (b : Rebase A B f m) (p : Peak A x K y) (l : m ≤ x)
    (t : Rebase p.down D f m) (s : Same D B (f m)) (z : D g i (f x)) :
    (b.peak l p).down g i (f x) := by
  have pre := t.same_tail b s p.down_same l
  obtain ⟨j,h,o⟩ := t.clean l z
  obtain ⟨v,k,u,e⟩ := (t.rel l o).mp z
  have a := (b.injects.both_down p (b.peak l p) rfl).apply u
  exact ((Foot.same (pre.trans (b.peak l p).down_same.symm) (b.mono h)).mp v).depart a e

theorem Holds.part (h : Holds A X a d) (p : Peak A x K y) (w : A.n = x+1)
    (ax : a < x) (s : Same D A x)
    (end' : ∀ {k i}, D k i x → p.down k i x)
    (len : X.n = x+d+1) (t : Slide D X a d (x+1)) : X.rho < A.rho := by
  obtain ⟨C,c,l,Y,v,j⟩ := p.move w 1
  have sl : x+1 ≤ C.n := by rw [l];have := p.left;simp only [border,Nat.one_mul];omega
  have eq : Same C p.down (x+1) := (j.restrict (by omega)).trans v.start
  have earlier : Same C D x := (eq.restrict (Nat.le_succ _)).trans (p.down_same.trans s.symm)
  have r := (t.restrict (Nat.le_succ _)).source earlier
  have b := r.add_span (fun l => Span.push_range ax l)
  have e := r.add_same
  have z := r.add_n
  have gx : μ x = x+d := push_right ax.le
  rw [gx] at e z
  have q := h.prefix c (by omega : a < x+1) sl (by omega : r.add.n = x+1+d)
    (e.restrict (by omega)) b
  suffices Into X r.add from lt_of_le_of_lt this.le q
  refine ⟨id,fun a => by simp only [id];omega,fun l _ => l,?_⟩
  intro k i j lj z'
  rw [len] at lj
  rw [Addr.map_id]
  change r.add k i j
  rcases (Nat.le_of_lt_succ lj).eq_or_lt with u|u
  case inr => exact (e u).mpr z'
  subst j
  rw [← gx] at z' e ⊢
  obtain ⟨m,y',o⟩ := Span.push_range ax (lt z')
  obtain ⟨v,g,f,u⟩ := t.back (Nat.lt_succ_self _) y' o z'
  exact (b.member (Nat.lt_succ_self _) y' o).mpr
    ⟨(Foot.same e (t.strict y')).mpr v,g,(eq (Nat.lt_succ_self _)).mpr (end' f),u⟩

theorem Controlled.swap_target (h : Controlled A X a d) (v : a+d < X.n)
    (e : Same Y X (a+d+1)) : Controlled A Y a d := by
  intro B T f b t l u
  obtain ⟨W,p,s⟩ := t.change (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) v)
    (e.symm.restrict (Nat.succ_le_succ (Nat.le_add_right _ _)))
  have pre := p.same_tail t s e.symm (Nat.succ_le_succ (Nat.le_add_right _ _))
  rw [show f (a+d+1) = f a+d+1 by rw [l (by omega : a ≤ a+d+1)];omega] at pre
  intro U E c ew start sl
  exact h b p l (u.trans s.symm) c ew (start.trans pre.symm) sl

theorem Controlled.shifted (ctrl : Controlled A X a d) (p : Peak A x K y)
    (w : A.n = x+1) (ax : a < x) (hit : Touch X a (a+d))
    (z : X.n = x+d+1) (sl : Slide p.down X a d (x+1))
    (old : Same X A (a+1)) (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1))
    (l : Linear f a) (pre : Same Y B (f a+1)) (gap : Within X B f a d) :
    Y.rho < B.rho := by
  obtain ⟨U,t,s⟩ := b.change (by rw [p.down_n];omega : a+1 ≤ p.down.n)
    (p.down_same.restrict ax)
  have same := pre
  rw [← l.succ (Nat.le_refl _)] at same
  have gap' : Within X U f a d := by
    intro k i t' v
    exact gap t' ((s (b.mono (Nat.lt_succ_self _))).mp v)
  have slide' := Rebase.transport_slide sl t c l
    (by rw [← l.succ (Nat.le_refl _)]; exact same.trans s.symm) gap' hit
    (by omega) (by rw [p.down_n]) (by omega) (old.trans (p.down_same.symm.restrict ax))
  rw [l.succ (Nat.le_of_lt ax)] at slide'
  exact (ctrl b c l same.symm).part (b.peak ax p) (b.end_eq ax w) (b.mono ax)
    (t.same_tail b s p.down_same ax) (fun q => b.down_subset p ax t s q)
    (by rw [c.end_eq (by omega : a+1 ≤ x+d) z,l.add (Nat.le_of_lt ax)]) slide'

theorem Scene.shifted {n j : Nat} {P : Scene n j} (ctrl : Controlled P.rhs P.lhs P.a d)
    (p : Peak P.rhs x K y) (w : P.rhs.n = x+1) (ax : P.a < x) (hit : Touch P.lhs P.a (P.a+d))
    (z : P.lhs.n = x+d+1) (sl : Slide p.down P.lhs P.a d (x+1))
    (top : P.Supports P.lhs d) :
    P.A.rho ≤ P.B.rho := by
  apply P.compare
  intro Q f v
  have u := v.maps
  exact le_of_lt (ctrl.shifted p w ax hit z sl (P.leftS.trans P.rightS.symm)
    u.right u.left u.linear v.window.same.symm (top.within v Q.rightS))

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.shifted
#print axioms OmegaY.Normalization.Scale.Table.Holds.part
