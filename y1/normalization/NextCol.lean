import Project
import Raise
import Simulation

/-! # Last-column increments and descent on an ordered prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C F G : Table} {x y a b K r L s i j : Nat}

def Comes (A B : Table) := A = B ∨ Desc A B

theorem Comes.trans (h : Comes A B) (t : Comes B C) : Comes A C := by
  rcases h with rfl|h
  · exact t
  rcases t with rfl|t
  · exact .inr h
  exact .inr (Relation.TransGen.trans h t)

theorem Comes.cut (h : Comes A B) (l : i < A.n) : Desc (A.take i) B := by
  rcases h with rfl|h
  · exact desc_take l
  exact desc_prefix h (Nat.le_of_lt l)

theorem Ordered.grow (o : Ordered A) (w : x < A.n) (v : 0 < x) :
    ∃ F K r y, ∃ p : Peak F x K r y, Ordered F ∧ F.n = x+1 ∧ p.down = A.take (x+1) := by
  obtain ⟨s,h,n,z,e,_⟩ := code_cut o w v
  subst x
  obtain ⟨_,_,_,p,t⟩ := snoc_down h n
  exact ⟨_,_,_,_,p,code_ordered _,by simp,t.trans e.symm⟩

theorem Short.desc (t : Short A x B x x) (s : Same A B x)
    (a : Ordered A) (b : Ordered B) (w : A.n = x+1) (u : B.n = x+1) : Desc A B := by
  have l : 0 < x := by obtain ⟨_,_,_,l,_⟩ := t;omega
  obtain ⟨v,g,n,r,e,baseeq⟩ := code_cut (x:=x) b (by omega) l
  subst x
  rw [take_long (Nat.le_of_eq u)] at e
  subst B
  clear b u baseeq
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,b,_⟩ := t
    exact False.elim (snoc_blank g b)
  | succ n ih =>
    obtain ⟨_,_,_,p,h⟩ := snoc_down g n
    have z := p.floor s t a
    have d := p.desc (by simp)
    rw [h] at z d
    rcases z with z|z
    · have e := z.eq (s.trans (snoc_same g _ _)) w (by simp)
      rwa [e]
    exact Relation.TransGen.trans (ih z (s.trans (snoc_same g _ _))) d

theorem AtMost.comes (h : AtMost A B x) (s : Same A B x)
    (a : Ordered A) (b : Ordered B) (w : A.n = x+1) (u : B.n = x+1) : Comes A B :=
  h.imp (fun t => t.eq s w u) (fun t => t.desc s a b w u)

theorem Peak.next (p : Peak G x K r y) (s : Same F G x)
    (h : Short p.down x F x x) (o : Ordered F) : AtMost G F x := by
  rcases compare_cols G x F x x with l|l|l
  · exact .inl l
  · exact .inr l
  exact False.elim (AtMost.block (p.floor s l o) (s.trans p.down_same.symm) h)

theorem Peak.max_return (p : Peak G x K r y) (o : Ordered G)
    (l : j < x) (v : Match p.down j p.down x j) : j ≤ y := by
  apply Nat.le_of_not_lt
  intro b
  have no : ¬ G K r y j := fun z =>
    ((p.right_iff (Nat.le_refl _)).mp ((v b).mp ((p.down_same l).mpr z))).2 ⟨rfl,rfl,rfl⟩
  obtain ⟨m,k,q,t,u,a,c⟩ := o l b p.bit no
  exact c ((p.diff.right t).mp ((v u).mp ((p.down_same l).mpr a)))

theorem Peak.raise (p : Peak A x K r y) : CanRaise p.down x K r y := by
  refine ⟨p.root_le,fun z => (p.down_same p.left).mpr (source p.bit z),p.left,
    fun z => (p.left_iff z).trans (p.down_same p.left).symm,
    fun l b => p.right_low l b,?_,?_⟩
  · intro q e
    have l := Nat.lt_of_le_of_lt p.root_le p.left
    have z := lt e
    exact (p.right_iff (Nat.le_refl _)).mpr
      ⟨refine p.bit ((p.down_same l).mp e),by omega⟩
  · intro k e
    exact (p.right_iff (Nat.le_refl _)).mpr ⟨layer p.bit e,by omega⟩

theorem CanRaise.unique (h : CanRaise A x K r y) (t : CanRaise A x L s y) :
    K = L ∧ r = s := by
  have eq : K = L := by
    rcases Nat.lt_trichotomy K L with u|u|u
    · have := h.low (Nat.le_refl _) (t.layer u)
      have := h.root;omega
    · exact u
    have := t.low (Nat.le_refl _) (h.layer u)
    have := t.root;omega
  subst L
  have u : ∀ {r s}, CanRaise A x K r y → CanRaise A x K s y → ¬ r < s := by
    intro r s b c e
    have a := b.valid (Nat.lt_of_lt_of_le e c.root)
    have v := c.prior (q:=r) (by
      rcases Nat.eq_or_lt_of_le c.root with f|f
      · rwa [f]
      exact Table.prior a (c.valid f) e)
    have := b.low (Nat.le_refl _) v
    omega
  exact ⟨rfl,Nat.le_antisymm (Nat.le_of_not_lt (u t h)) (Nat.le_of_not_lt (u h t))⟩

theorem Peak.unraise (p : Peak A x K r y) (w : A.n = x+1) : p.raise.result = A := by
  apply column_ext ((put_same p.raise.fits).trans p.down_same) rfl w
  intro k q i
  rw [put_last]
  constructor
  · rintro (⟨v,h⟩|⟨rfl,rfl,rfl⟩)
    · rcases Nat.lt_or_ge i y with z|z
      · have c := (p.left_iff z).mp v
        have u : A k q y x := by
          rcases h with z'|⟨rfl,z'⟩
          · exact refine (layer p.bit z') (root c)
          · rcases Nat.eq_or_lt_of_le z' with v'|v'
            · rw [v'];exact p.bit
            have t := root c
            rcases Nat.eq_or_lt_of_le p.root_le with e|e
            · exact refine p.bit (by rwa [e])
            exact refine p.bit (prior t (source p.bit e) v')
        exact trans c u
      exact ((p.right_iff z).mp v).1
    exact p.bit
  intro v
  by_cases u : i = y ∧ k = K ∧ q = r
  · exact .inr ⟨u.2.1,u.2.2,u.1⟩
  have low := p.high v
  refine .inl ⟨?_,?_⟩
  · rcases Nat.lt_or_ge i y with z|z
    · exact (p.left_iff z).mpr ((branch (p.lower_path v
        (Nat.le_trans (le v) (Nat.le_of_lt z))) z).mp v)
    exact (p.right_iff z).mpr ⟨v,u⟩
  · rcases Nat.eq_or_lt_of_le low.1 with eq|l
    · exact .inr ⟨eq,low.2.1 eq⟩
    exact .inl l

end OneY.Normalization.Table
