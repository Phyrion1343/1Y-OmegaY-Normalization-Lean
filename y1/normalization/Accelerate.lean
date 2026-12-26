import Termination

/-! # Termination with a finite budget for arbitrary admissible shortcuts -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

/-- The counter counts remaining fast edits. Only the protected rule
can run after the counter reaches zero. The fast phase may choose *any*
admissible edit, including a complete virtual contraction. -/
inductive Phase : Nat × Table → Nat × Table → Prop where
  | fast {A B : Table} {n : Nat} : Edit A B → Phase (n+1,A) (n,B)
  | core {A B : Table} : CoreStep A B → Phase (0,A) (0,B)

namespace Phase
abbrev Steps := Relation.ReflTransGen Phase

theorem terminates : WellFounded (flip Phase) := by
  constructor
  rintro ⟨n,A⟩
  induction n generalizing A with
  | zero =>
    induction A using core_terminates.induction with
    | h A ih =>
      apply Acc.intro
      intro x e
      change Phase (0,A) x at e
      cases e with
      | core h => exact ih _ h
  | succ n ih =>
    apply Acc.intro
    intro x e
    change Phase (n+1,A) x at e
    cases e with
    | fast h => exact ih _

theorem progress (r : Nat) (h : CoreStep A B) : ∃ p, Phase (r,A) p := by
  cases r with
  | zero => exact ⟨_,.core h⟩
  | succ => exact ⟨_,.fast h.edit⟩

theorem edits {p q : Nat × Table} (h : Steps p q) : Edits p.2 q.2 := by
  induction h with
  | refl => exact .refl
  | tail _ t ih =>
    cases t with
    | fast e => exact ih.tail e
    | core e => exact ih.tail e.edit

theorem normal (s : ZeroY.Expr) {p : Nat × Table}
    (h : Steps (n,code s) p) (w : ¬∃ t, Phase p t) : p.2 = code (normalForm s) :=
  (edits h).normal (by
    rintro ⟨_,b⟩
    exact w (progress p.1 b))

theorem finishes (p : Nat × Table) : ∃ q, Steps p q ∧ ¬∃ t, Phase q t := by
  induction p using terminates.induction with
  | h p ih =>
    by_cases h : ∃ q, Phase p q
    · obtain ⟨q,g⟩ := h
      obtain ⟨z,t,e⟩ := ih q g
      exact ⟨z,t.head g,e⟩
    exact ⟨p,.refl,h⟩

theorem normalizes (s : ZeroY.Expr) (n : Nat) :
    ∃ m, Steps (n,code s) (m,code (normalForm s)) := by
  obtain ⟨⟨m,A⟩,t,e⟩ := finishes (n,code s)
  exact ⟨m,by rw [←normal s t e];exact t⟩

end Phase

#print axioms Phase.terminates
#print axioms Phase.normalizes

end OneY.Normalization.Table
