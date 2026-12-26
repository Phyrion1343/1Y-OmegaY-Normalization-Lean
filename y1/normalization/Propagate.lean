import Weakening
import Projection

/-! # Last-column lower bounds transported across prefix changes -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {x y K r s a d i k q : Nat} {f : Stretch}

local notation "H" => Stretch.shift a d
local notation "J" => Stretch.shift (f a) d

theorem Slide.stop_at (h : Slide B Y (f a) d (f x))
    (z : Stop B f k q i) (l : f.dn i < x) :
    (J).up i = (J).up (f (f.dn i)) ∨
    Y k ((J).up q) ((J).up i) ((J).up (f (f.dn i))) :=
  z.imp (congrArg (J).up) (h.image (f.strict l)).mpr

theorem carry_after (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1))
    (lin : f.Linear a) (ax : a < x) (h : Slide B Y (f a) d (f x))
    (v : B k q i (f x))
    (u : X k ((H).up (f.dn q)) ((H).up (f.dn i)) (x+d)) :
    Y k ((J).up q) ((J).up i) (f (x+d)) := by
  have t := b.clean ax v
  obtain ⟨g,w⟩ := ((b.rel ax).mp v).1
  have j := c.injects.apply u
  have e : ∀ i, f ((H).up i) = (J).up (f i) := commute_up lin d
  rw [e,e] at j
  have z : Y k ((J).up q) ((J).up (f (f.dn i))) (f (x+d)) := by
    rcases Slide.stop_at h g (Nat.lt_of_le_of_lt (f.dn_mono (le v)) t) with r|r
    · rw [r];exact j
    · exact refine j r
  rcases Slide.stop_at h w t with r|r
  · rw [r];exact z
  · exact trans r z

theorem Proxy.after (p : Peak A x K r y)
    (t : Proxy p X (H).up s)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1))
    (lin : f.Linear a) (ax : a < x) (h : Slide B Y (f a) d (f x))
    (pre : Same Y B (f a+1))
    (sr : s = (H).up r ∨ (s = r ∧ r = a)) :
    Proxy (b.peak ax p) Y (J).up (f s) := by
  have e : ∀ i, f ((H).up i) = (J).up (f i) := commute_up lin d
  have eq : (H).up x = x+d := push_right _ (Nat.le_of_lt ax)
  have hit := c.injects.apply t.hit
  rw [e,e] at hit
  refine ⟨hit,?_⟩
  intro k q i l v
  obtain ⟨w,g⟩ := ((b.peak ax p).right_iff l).mp v
  obtain ⟨ad,u⟩ := (b.rel ax).mp w
  have iy : y ≤ f.dn i := f.reflects (Nat.le_trans l (f.infl i))
  by_cases z : f.dn i = y ∧ k = K ∧ f.dn q = r
  · obtain ⟨z,rfl,q'⟩ := z
    have i' := Nat.le_antisymm (f.adj.mp (Nat.le_of_eq z)) l
    have nz : q < f r := Nat.lt_of_le_of_ne (f.adj.mp (Nat.le_of_eq q'))
      (fun t' => g ⟨i',rfl,t'⟩)
    have ra : r ≤ a := Nat.le_of_not_lt (fun t' => Nat.ne_of_lt (lin.thin t' nz) q')
    have p' := ad.1
    unfold Stop at p'
    rw [q'] at p'
    have kk := p'.resolve_left (Nat.ne_of_lt nz)
    rw [i']
    rcases sr with r'|⟨r',j⟩
    · rw [r',e] at hit ⊢
      exact ⟨refine hit ((h.image (f.strict (Nat.lt_of_le_of_lt p.root_le p.left))).mpr kk),
        .inr ⟨rfl,(J).strict nz⟩⟩
    · rw [r'] at hit ⊢
      have w' : (J).up q = q := push_left _ (Nat.lt_of_lt_of_le nz (f.mono ra))
      rw [w']
      exact ⟨refine hit ((pre (Nat.lt_succ_of_le (f.mono ra))).mpr kk),.inr ⟨rfl,nz⟩⟩
  obtain ⟨m,o⟩ := t.right iy ((p.right_iff iy).mpr ⟨u,z⟩)
  rw [eq] at m
  have s' := carry_after b c lin ax h w m
  rw [← eq,e] at s'
  refine ⟨s',?_⟩
  rcases o with r'|⟨k',q'⟩
  · exact .inl r'
  refine .inr ⟨k',Nat.lt_of_le_of_lt ((J).mono (f.infl q)) ?_⟩
  rw [← e]
  exact f.strict q'

theorem Proxy.le {g : Nat → Nat} (p : Peak A x K r y) (t : Proxy p X g s)
    (w : A.n = x+1) (l : Increasing g) (h : ∀ j, j < x → MapsAt A X g j) :
    A.rho ≤ X.rho := by
  apply Weaker.le (f:=g)
  refine ⟨l,fun u => Nat.lt_of_le_of_lt (l.le (by omega)) (bound t.hit),?_⟩
  intro i hi
  rw [w] at hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
  · subst i
    exact .inr ⟨_,_,_,_,p,Isolated.last w p.root_le p.left _,t⟩
  · exact .inl (h _ e)

/-- Includes exact images, rounded-up images, and the case of a
saturated return at the new anchor. -/
structure Covered (p : Peak A x K r y) (X : Table) (a d : Nat) : Prop where
  width : A.n = x+1
  right : x+d < X.n
  cut : a < x
  slide : Slide A X a d x
  top : ∃ s, Proxy p X (Stretch.shift a d).up s ∧
    (s = (Stretch.shift a d).up r ∨ (s = r ∧ r = a))

theorem Covered.after {p : Peak A x K r y} (t : Covered p X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (lin : f.Linear a)
    (pre : Same Y B (f a+1)) (old : Same X A (a+1))
    (gap : Within X B f a d) (dp : 0 < d) :
    B.rho ≤ Y.rho := by
  obtain ⟨s,u,v⟩ := t.top
  have h := Rebase.transport_slide t.slide b c lin pre gap dp t.cut
    (by rw [t.width];omega) (Nat.le_of_lt t.right) old
  exact (u.after p b c lin t.cut h pre v).le _ (b.end_eq t.cut t.width)
    (fun ⦃_ _⦄ l => (J).strict l) (fun _ l ⦃_ _ _⦄ e => (h.image l).mpr e)

theorem Scene.covered {m n : Nat} {P : Scene m n} {p : Peak P.lhs x K r y}
    (t : Covered p P.rhs P.a d) (top : P.Supports P.rhs d) (dp : 0 < d) :
    P.A.rho ≤ P.B.rho := by
  apply P.compare
  intro Q f w
  exact t.after w.maps.left w.maps.right w.maps.linear w.window.same
    (P.rightS.trans P.leftS.symm) (w.window.refs top) dp

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Scene.covered
