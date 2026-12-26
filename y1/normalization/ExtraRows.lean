import Frame
import Bridge

/-! # Accounting for reference rows that remain after a background change -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B Y : Table} {x y z m K r L s a d k q i : Nat} {f : Stretch}

/-- A row strictly in front of the image of the active row may
remain when the actual peak is lowered. -/
def Extra (B : Table) (f : Stretch) (K r y k q i : Nat) :=
  i = f y ∧ k = K ∧ f.dn q = r ∧ q < f r ∧ B K q q (f r)

theorem Clear.no (h : Clear B f K r) : ¬ Extra B f K r y k q i := by
  rintro ⟨_,_,t,l,c⟩
  exact Nat.ne_of_lt l (h t (.inr (by rw [t]; exact c)))

theorem Rebase.after_peak (h : Rebase A B f m) (t : m ≤ x)
    (p : Peak A x K r y) (u : Peak B (f x) K (f r) (f y)) (v : f y ≤ i) :
    u.down k q i (f x) ↔
      (Admit B f k q i ∧ p.down k (f.dn q) (f.dn i) x) ∨ Extra B f K r y k q i := by
  have g : y ≤ f.dn i := f.reflects (Nat.le_trans v (f.infl _))
  rw [u.right_iff v,h.rel t,p.right_iff g]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    by_cases z : f.dn i = y ∧ k = K ∧ f.dn q = r
    · obtain ⟨l,rfl,e⟩ := z
      have eq := Nat.le_antisymm (f.adj.mp (Nat.le_of_eq l)) v
      have lt' : q < f r := Nat.lt_of_le_of_ne (f.adj.mp (Nat.le_of_eq e))
        (fun h => c ⟨eq,rfl,h⟩)
      have u' := a.1
      unfold Stop at u'
      rw [e] at u'
      exact .inr ⟨eq,rfl,e,lt',u'.resolve_left (Nat.ne_of_lt lt')⟩
    · exact .inl ⟨a,b,z⟩
  · rintro (⟨a,b,c⟩|⟨e,rfl,u',l,g⟩)
    · refine ⟨⟨a,b⟩,?_⟩
      rintro ⟨rfl,rfl,rfl⟩
      exact c ⟨f.project _,rfl,f.project _⟩
    · rw [e]
      exact ⟨⟨⟨.inr (by rw [u'];exact g),stop_right _ _ _ _ _⟩,
        by rw [f.project,u']; exact p.bit⟩,fun h => Nat.ne_of_lt l h.2.2⟩

/-- The two active rows either receive the same new rows, at corresponding
columns, or are both protected from insertions. -/
def PairRows (B Y : Table) (f : Stretch) (a d K r y L s z : Nat) :=
  (Clear B f K r ∧ Clear Y f L s) ∨
  (K = L ∧ r = s ∧ z = push a d y)

theorem extra_early (e : Extra B f K r y k q i) (l : f.Linear a) : r ≤ a ∧ q < f a := by
  have r₀ : r ≤ a :=
    Nat.le_of_not_gt (fun v => (clear_right B l v K).no e)
  exact ⟨r₀,Nat.lt_of_lt_of_le e.2.2.2.1 (f.mono r₀)⟩

theorem PairRows.extra (h : PairRows B Y f a d K r y L s z) (l : f.Linear a)
    (pre : Same Y B (f a+1)) (v : f z ≤ i) :
    Extra Y f L s z k q i ↔
      Admit Y (Stretch.shift (f a) d) k q i ∧
        Extra B f K r y k (pull (f a) d q) (pull (f a) d i) := by
  rcases h with ⟨b,u⟩|⟨rfl,rfl,rfl⟩
  · exact iff_of_false u.no (fun e => b.no e.2)
  rw [commute_up l] at v
  have eq : pull (f a) d i = f y ↔ i = push (f a) d (f y) :=
    ⟨fun e => Nat.le_antisymm (pull_le_iff.mp (Nat.le_of_eq e)) v,fun e => e ▸ pull_push _ _ _⟩
  constructor
  · intro e
    obtain ⟨t,w⟩ := extra_early e l
    obtain ⟨u,rfl,p,g,b⟩ := e
    rw [commute_up l] at u
    refine ⟨⟨stop_outside _ _ _ (.inl w),?_⟩,eq.mpr u,rfl,?_,?_,?_⟩
    · rw [u]; exact stop_right _ _ _ _ _
    · rwa [pull_left _ (Nat.le_of_lt w)]
    · rwa [pull_left _ (Nat.le_of_lt w)]
    · rw [pull_left _ (Nat.le_of_lt w)]
      exact (pre (Nat.lt_succ_of_le (f.mono t))).mp b
  · rintro ⟨_,e⟩
    obtain ⟨t,w⟩ := extra_early e l
    have a' : q < f a := Nat.lt_of_not_ge (fun r => Nat.not_le.mpr w (pull_after r d))
    rw [pull_left _ (Nat.le_of_lt a')] at e
    exact ⟨(eq.mp e.1).trans (commute_up l d y).symm,e.2.1,e.2.2.1,e.2.2.2.1,
      (pre (Nat.lt_succ_of_le (f.mono t))).mpr e.2.2.2.2⟩

end OneY.Normalization.Table
