import Twig

/-! # Appending the same projecting child on both sides -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V W : Table} {u : Gate A} {p : Plan u} {c L s j a K r k q x : Nat} {D F X T Z : Table} {i t b : Nat}

/-- The sole suffix column is independent of all the intervening
columns. Its parent indices do not move. -/
abbrev Extended (u : Gate A) (F T : Table) := Paste u.childTable F T (u.a+1)

namespace Extended
variable (h : Extended u F T)
include h

theorem len' : T.n = F.n+1 := by
  have w := h.size
  rw [h.ins.width]
  change u.a+1+1+(F.n-(u.a+1)) = _
  omega

theorem last : T k q i F.n ↔ u.childTable k q i (u.a+1) := by
  have w := h.len
  rcases Nat.lt_or_ge i (u.a+1) with l|l
  · have b := h.ins.early_bit (k:=k) (q:=q) (t:=u.a+1) l
    rwa [push_base,w] at b
  exact iff_of_false (fun v => h.ins.free l (by rw [w];exact lt v) (by rw [w]) v)
    (fun v => Nat.not_lt.mpr l (lt v))

theorem anchor (active : u.Active) : Touch T u.a F.n := by
  obtain ⟨_,_,v⟩ := u.clash.root active
  exact touch (h.last.mpr (twig.link.mpr v))
end Extended

namespace Plan
variable (p : Plan u)

theorem extend : ∃ T, Extended u p.F T ∧ Ordered T := by
  obtain ⟨T,h⟩ := Paste.build ((p.same.restrict u.cut).trans twig.same.symm)
    (by rw [p.slice.left];have := u.cut;omega : u.a+1 ≤ p.F.n)
    (show u.a+1 ≤ u.childTable.n from Nat.le_succ _)
  exact ⟨_,h,h.ordered (twig.ordered u.clash.ordered) p.ordered p.child_accept⟩

theorem append_split (e : Division A B c L s j) (ca : c < u.a) (l : u.last ≤ j)
    (h : Extended u p.F T) (o : Ordered T) :
    ∃ W, Paste B T W (c+1) ∧ Ordered W ∧ Same W A u.x ∧ Short A u.x W u.x u.x := by
  have v := u.cut
  have w := p.slice.left
  have m := Extended.len' h
  have s' := h.start
  rw [w] at s'
  have ac : Accept B T (c+1) := by
    intro i t g z b y
    rcases Nat.eq_or_lt_of_le (show i ≤ p.F.n by omega) with e'|e'
    · subst i;exact allows_touch (Extended.anchor h p.active) ca _ _
    have hi := Nat.le_trans (Nat.le_add_right u.x u.d) l
    exact (e.accept u.valid p.prev w p.advance hi g e' b y).change h.start e'
  have l' : c+1 ≤ B.n := Nat.le_of_lt (bound e.link)
  have pre := (s'.restrict (Nat.le_succ _)).trans p.prev
  obtain ⟨W,b'⟩ := Paste.build ((pre.restrict (by omega)).trans e.same.symm)
    (by omega) l'
  have same : Same W p.F p.F.n := (b'.start.restrict (by omega)).trans h.start
  have hi : Same W p.F (u.x+1) := by rw [← w];exact same
  obtain ⟨i,k,q,a,g,t,y⟩ := p.advance
  exact ⟨_,b',b'.ordered e.valid o ac,(hi.restrict (Nat.le_succ _)).trans p.prev,
    _,_,_,a,(hi (Nat.lt_succ_self _)).mpr g,t,
    fun ⦃_ _ _⦄ r' v' => (y r' v').trans (hi (Nat.lt_succ_self _)).symm⟩

end Plan

theorem ShiftCover.enlarge (h : ShiftCover X V c 1) (s' : Same W V V.n)
    (w : V.n ≤ W.n) (l : c+1 ≤ X.n) :
    ShiftCover X W c 1 := by
  refine ⟨h.first.same s'.symm (fun _ v => h.inc.bound (Nat.lt_of_lt_of_le v l)),
    fun a => Nat.lt_of_lt_of_le (h.inc.bound a) w,h.inc.inc,?_⟩
  exact fun ⦃_ _ _ _⦄ v b => (s' (h.inc.bound v)).mpr (h.inc.apply b)

theorem Extended.cover (h : Extended u X T)
    (ca : c < u.a) (s' : Same u.X X (u.a+1))
    (v : ShiftCover X V c 1) (z : X.n+1 < V.n)
    (link : ∀ {k q}, u.X k q u.a u.anchor →
      V k (push c 1 q) (u.a+1) (X.n+1)) : ShiftCover T V c 1 := by
  have w := h.size
  let f := Stretch.shift c 1
  have e : f X.n = X.n+1 := push_right _ (by omega)
  refine ⟨v.first.congr (h.start.symm.restrict (by omega)),?_,fun l _ => f.strict l,?_⟩
  · intro i l
    rw [Extended.len' h] at l
    exact Nat.lt_of_le_of_lt (f.mono (Nat.le_of_lt_succ l)) (by rwa [e])
  intro k q i j l b
  rw [Extended.len' h] at l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with je|r'
  case inr => exact v.inc.apply ((h.start r').mp b)
  subst j
  have m := (Extended.last h).mp b
  have u' := link (twig.last.mp m).2.2
  change V k (f q) (f i) (f X.n)
  rw [e]
  rw [← (show f u.a = u.a+1 from push_right _ (Nat.le_of_lt ca))] at u'
  rcases Nat.eq_or_lt_of_le (twig.last.mp m).1 with e'|e'
  · rwa [e']
  exact (branch u' (f.strict e')).mpr
    (v.inc.apply ((s' (Nat.lt_succ_self _)).mp (twig.left e' m)))

end OneY.Normalization.Table
