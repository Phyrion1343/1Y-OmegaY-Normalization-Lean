import Price

/-! # Strict grading on bottom ancestors and splits -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

/-- A branch is marked precisely when its live head has a predecessor
of the same origin. The proof term itself does not enter the code. -/
def Charged (A : Table) (o : Nat → Nat) (n i m : Nat) :=
  ∃ d J r, o d = o i ∧ Mark A d i J r ∧ m = price o n J r

noncomputable def fee (A : Table) (o : Nat → Nat) (n i : Nat) : Nat := by
  classical
  exact if f : ∃ m, Charged A o n i m then f.choose else 0

theorem fee.spec (A : Table) (o : Nat → Nat) (n i : Nat) :
    fee A o n i = 0 ∨ Charged A o n i (fee A o n i) := by
  unfold fee;split
  · next f => exact .inr f.choose_spec
  exact .inl rfl

theorem Mark.bill (f : Mark A d i J r) (h : o d = o i) (n : Nat) :
    fee A o n i = price o n J r := by
  have e : ∃ m, Charged A o n i m := ⟨_,_,_,_,h,f,rfl⟩
  unfold fee;rw [dif_pos e]
  obtain ⟨a,K,s,_,v,b⟩ := e.choose_spec
  have y := f.parent.only_parent v.parent
  subst a
  obtain ⟨rfl,rfl⟩ := f.label.unique v.label
  exact b

/-- An execution is bounded in origin and extraction level. -/
structure Chart (A : Table) (o : Nat → Nat) (n M : Nat) : Prop where
  ord : Ordered A
  tags : Tagged A o n
  levels : Limited A M

def stride (n M : Nat) := M*(n+1)
def grade (o : Nat → Nat) (n M i u : Nat) := o i * stride n M + u
noncomputable def treeGrade (A : Table) (o : Nat → Nat) (n M i : Nat) :=
  grade o n M i (fee A o n i)


theorem grade.mono (e : o i ≤ p₀ j) (l : u ≤ v) :
    grade o n M i u ≤ grade p₀ n M j v :=
  Nat.add_le_add (Nat.mul_le_mul_right _ e) l

theorem grade.lt (e : o i ≤ p₀ j) (l : u < v) :
    grade o n M i u < grade p₀ n M j v :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ e) l

theorem grade.up (e : o i < p₀ j) (l : u < stride n M) :
    grade o n M i u < grade p₀ n M j v := by
  have h := Nat.mul_le_mul_right (stride n M) e
  rw [Nat.succ_mul] at h
  unfold grade;omega

namespace Chart
variable (v' : Chart A o n M)
include v'

theorem bit_bound (e : A k q i t) : price o n k q < stride n M :=
  price.bound (v'.tags ((touch (root e)).live v'.ord)).bound (v'.levels e)

theorem positive (l : Live A i) : 0 < stride n M := by
  obtain ⟨_,_,b⟩ := l
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (v'.bit_bound b)

theorem fee_bound (l : Live A i) : fee A o n i < stride n M := by
  rcases fee.spec A o n i with z|⟨d,J,r,_,h,z⟩
  · rw [z];exact v'.positive l
  rw [z];exact v'.bit_bound h.label.bit

theorem total (l : Live A i) (s : u < stride n M) :
    grade o n M i u < n * stride n M := by
  have h := Nat.mul_le_mul_right (stride n M) (v'.tags l).bound
  rw [Nat.succ_mul] at h
  unfold grade;omega

theorem tree_limit (l : Live A i) : treeGrade A o n M i < n * stride n M :=
  v'.total l (v'.fee_bound l)

theorem above (l : Live A i) (g : RowAt A i K r) (s : Static A i K r)
    (h : ∀ ⦃d J q⦄, o d = o i → Mark A d i J q →
      J < K ∨ J = K ∧ renew d i q < r) :
    fee A o n i < price o n K r := by
  rcases fee.spec A o n i with z|⟨d,J,b,e,f,z⟩
  · rw [z];unfold price;omega
  rw [z];exact v'.tags.above_mark v'.ord l f e g s (h e f)

theorem up (f : Child A i j) (l : Live A j) :
    treeGrade A o n M i < treeGrade A o n M j := by
  have y := f.path.live v'.ord
  have g := (v'.tags l).above f
  rcases Nat.eq_or_lt_of_le g.1 with e|e
  case inr => exact grade.up e (v'.fee_bound y)
  obtain ⟨K,r,z⟩ := g.2 e
  unfold treeGrade;rw [z.bill e]
  apply grade.lt (Nat.le_of_eq e)
  apply v'.above y (at_row z.label.bit) z.quiet
  intro d J q _ p
  obtain ⟨_,_,b,m⟩ := (p.grows f l).of_child v'.ord f (.inl rfl)
  have := z.label.high b
  omega

theorem asc (b : Touch A i j) (l : Live A j) :
    treeGrade A o n M i < treeGrade A o n M j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨d,u,m,g⟩ := finite_pick (fun d => Touch A d j) j ⟨i,b.lt,b⟩
    have v : Child A d j := ⟨m,fun x y => Nat.not_le_of_lt x (g _ y.lt y)⟩
    have t := v'.up v l
    rcases Nat.eq_or_lt_of_le (g i b.lt b) with e|e
    · rwa [e]
    exact Nat.lt_trans (ih _ u (b.earlier m e) (m.live v'.ord)) t

theorem split_above {w : Gate A} {p : Plan w} (k' : p.Pick c K r) (l : Live A c) :
    fee A o n c < price o n K r :=
  v'.above l k'.at_row k'.static fun ⦃_ _ _⦄ _ z => k'.higher z
end Chart

end OneY.Normalization.Table
