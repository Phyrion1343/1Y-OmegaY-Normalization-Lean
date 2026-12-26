import BranchLow

/-! # A split strictly raises the strength above an existing mark -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

variable {w : Gate A} {p' : Plan w}

theorem Mark.strict_self (h : Mark A d i J r) (z : ¬A k d d i) :
    J < k ∨ J = k ∧ renew d i r < i := by
  have l := le h.label.bit
  have v := h.parent.path.lt
  by_cases t : k < J ∨ k = J ∧ d ≤ r
  · exact False.elim (z (RowAt.down (.inl rfl) h.label.bit t))
  unfold renew
  split <;> omega

/-- In a low return the old row cannot be missing on the right
when its root is a marked column. -/
theorem Plan.Low.rises (z : p'.Low) (h : Mark A d p'.r J r) (b : A p'.K d d p'.r) :
    w.X p'.K p'.r w.anchor w.last := by
  apply (w.start (Nat.lt_succ_self _)).mp
  by_contra n
  have l := le z.link
  have g := lt b
  have q := touch (root z.left_bit)
  have e := h.stuck w.valid (Nat.le_trans l (Nat.le_of_lt w.start_anchor)) (z.lower b) q n
  have u : TallAt A w.anchor p'.K d w.last := by
    obtain ⟨c,t,v⟩ := (w.final p'.active).child
    have y := p'.from_anchor t v.le z.link
    have p : p'.r ≤ push w.a w.d p'.r := by unfold push;split <;> omega
    exact ⟨_,_,_,y,.inr ⟨rfl,by omega⟩,v⟩
  obtain ⟨_,f⟩ := (h.old b (Nat.le_trans l (Nat.le_of_lt w.start_anchor)) q e).2 u
  obtain ⟨_,t⟩ := f
  have := (t.high z.left_bit).2.1 rfl;omega

theorem Passed.block (h : Passed A i K r t) (e : Excess A a m x) (l : i ≤ a)
    (u : x ≤ t) (v : a = i → A K r i m) : False := by
  obtain ⟨d,j,rfl,rfl,z⟩ := e
  exact h l u v z

theorem Mark.contradiction_at (h : Mark A d i J r) (w : Gate A) (l : i ≤ w.a)
    (u : w.last ≤ t) (b : A k d d i) (z : EndAt A i k i t)
    (e : w.a = i → A k i i w.anchor) (y : Top A t k i) : False :=
  (h.shield b z y).block w.excess l u
    (fun g => (w.back (Nat.le_of_eq g.symm)).mp (e g))

theorem Plan.Cap.last (v : p'.Cap) : Peak A w.last p'.K p'.r w.anchor := by
  obtain ⟨a,b,c⟩ := Slice.lost p'.old v.2.2.1 v.2.2.2
  rw [a,b,c]
  exact p'.old.change w.start (Nat.lt_succ_self _)

theorem Plan.Extra.below (z : p'.Extra) (v : Risk A p'.cutAt p'.r p'.K)
    (h : Mark A d p'.r J r) : ¬ A p'.K d d p'.r := by
  intro b
  rcases z with z | ⟨c,g,m,_⟩
  · exact z.2 (z.1.rises h b)
  have w' : ¬Risk A (w.last+1) p'.r p'.K :=
    fun u => (g.resolve_left m).2 ⟨c,u⟩
  have t : EndAt A p'.r p'.K p'.r w.last := by
    refine ⟨?_,fun u => w' (risk_tall.mpr u)⟩
    have le' := le c.1.link
    have l : p'.cutAt = p'.b := if_pos g
    have a := (risk_tall.mp v).at_start w.valid (Nat.lt_of_le_of_lt le' p'.first)
    rw [l] at a
    exact a.trans (.inr p'.hit)
  exact h.contradiction_at w (le c.1.link) (Nat.le_refl _) b t
    (fun y => by have t' := c.1.link; rwa [y] at t') ⟨_,c.last⟩

theorem Plan.inherited_above (p : Plan w) (t : RootAlert A p.cutAt w.a w.H w.g)
    (h : Mark A d w.g J r) : ¬ A w.H d d w.g := by
  intro b
  have g := t.1
  have v := w.pressing p.active
  have y : A w.H d w.a w.anchor :=
    w.predecessor (RowAt.pred b w.row) (.inr ⟨rfl,lt b⟩)
  have z := h.stuck w.valid (Nat.le_of_lt g) y (touch (root (w.row.resolve_left
    (Nat.ne_of_lt g))) |>.trans v) w.not_here
  obtain ⟨_,j,l,_,e⟩ := t
  have k := p.next.height w.valid (Nat.le_trans p.b_le l) e
  have u : TallAt A w.a w.H d w.anchor :=
    ⟨_,_,_,k,.inr ⟨rfl,lt b⟩,p.throughA⟩
  exact ((h.old b (Nat.le_of_lt g) ((touch (w.row.resolve_left
    (Nat.ne_of_lt g))).trans v) z).2 u).1 ((w.final p.active).live w.valid)

theorem Plan.Pick.higher (k' : p'.Pick c L s) (h : Mark A d c J r) :
    J < L ∨ J = L ∧ renew d c r < s := by
  cases k' with
  | low z v => exact h.strict_self (z.below v h)
  | inherited _ t => exact h.strict_self (p'.inherited_above t h)
  | direct => exact h.below p'.active

end OneY.Normalization.Table
