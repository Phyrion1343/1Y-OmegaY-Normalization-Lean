import Tall
import Pay

/-! # Detecting the cut required for an unsplit suffix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A S X F G T : Table} {m K r t k q i j a d u n y w x b : Nat}

/-- This is the row-root test in the algorithm. A reference need only
be sought up to the end of the high interval. -/
def RootAlert (A : Table) (t a K r : Nat) :=
  r < a ∧ ∃ j, t ≤ j ∧ HighAt A r K j ∧ A K r a j

theorem alert_iff (o : Ordered A) (l : a < t) :
    RootAlert A t a K r ↔ r < a ∧ Risk A t r K ∧ Uses A t a K r := by
  constructor
  · rintro ⟨v,j,w,h,b⟩;exact ⟨v,⟨j,w,h⟩,j,w,b⟩
  rintro ⟨v,h,j,w,b⟩
  exact ⟨v,j,w,((h.earlier (Nat.le_of_lt l)).at_start o v).trans (touch b),b⟩

theorem Secured.of_predecessor (o : Ordered A) (l : a < t)
    (u : ¬Tall A t a K r) (e : ¬RootAlert A t a K r)
    (p : Peak G m K r a) (s : Same A G (a+1))
    (a' : ∀ {k q}, X k q a (a+n) ↔ p.down k q a m) :
    Secured A X t a n := by
  have g : ∀ {k q}, Uses A t a k q → X k q a (a+n) ∨ k = K ∧ q = r := by
    intro k q z
    have w := not_tall u z
    obtain ⟨j,_,b⟩ := z
    have c := bit_below s (Nat.lt_succ_self _) b p.bit w
    by_cases b' : k = K ∧ q = r
    · exact .inr b'
    exact .inl (a'.mpr ((p.right_iff (Nat.le_refl _)).mpr ⟨c,fun t' => b' t'.2⟩))
  by_cases w : Uses A t a K r
  · refine .inr ⟨K,r,p.root_le,?_,g,fun z => not_tall u z⟩
    intro risk
    rcases Nat.eq_or_lt_of_le p.root_le with eq|v
    · subst r; exact u (risk_tall.mp risk)
    exact e ((alert_iff o l).mpr ⟨v,risk,w⟩)
  left
  intro k q h
  exact (g h).resolve_right (by rintro ⟨rfl,rfl⟩;exact w h)

theorem Secured.same (h : Secured A X t a n) (s : Same F X (a+n+1)) :
    Secured A F t a n := by
  rcases h with h|⟨k,q,l,z,g,r'⟩
  · exact .inl fun v => (s (Nat.lt_succ_self _)).mpr (h v)
  exact .inr ⟨k,q,l,z,fun v => (g v).imp_left (s (Nat.lt_succ_self _)).mpr,r'⟩

theorem Mismatch.secured {p : Peak G m K r a} {Z : Table} (h : Mismatch p X Z x n)
    (s : Same A X (a+1)) (o : Ordered A) (l : a < t)
    (u : ¬Tall A t a K r) (e : ¬RootAlert A t a K r) :
    Secured A X t a ((n+1)*(m-a)) :=
  Secured.of_predecessor o l u e p (s.trans (h.same.restrict p.left))
    (h.seam (Nat.le_refl _))

theorem Secured.of_bit (s : Same A X (a+1))
    (z : X K r a (a+n)) (v : ¬ Tall A t a K r) : Secured A X t a n := by
  left
  intro k q g
  have h := not_tall v g
  obtain ⟨_,_,w⟩ := g
  exact bit_below s (Nat.lt_succ_self _) w z h

end OneY.Normalization.Table
