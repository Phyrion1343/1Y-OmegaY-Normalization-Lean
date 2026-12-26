import SplitPayment

/-! # All retained suffixes and their attachment to the edited prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

namespace Division
variable (v' : Division A B a H r x)
include v'

theorem rest_paid (z : Account A o n M L g) (l : x+1 < j) :
    Funded B (o ∘ pull a 1) n M L g j := by
  obtain ⟨S,p,q⟩ := v'.skipped
  have h := v'.left
  have y : ∀ i, (o ∘ pull a 1) (push (a+1) (x+1-a) i) =
      (o ∘ push (a+1) (x-a)) i := by
    intro i
    simp only [Function.comp_apply]
    rcases Nat.lt_or_ge i (a+1) with b|b
    · rw [push_left _ b,push_left _ b,pull_left _ (Nat.le_of_lt_succ b)]
    rw [push_right _ b,push_right _ b,show i+(x+1-a) = i+(x-a)+1 by omega,
      pull_succ (by omega : a ≤ i+(x-a))]
  apply q.funded_at y _ (by omega)
  intro i t
  exact (p.funded_iff (p₀:=o) (o:=o ∘ push (a+1) (x-a)) t (fun _ => rfl)).mp (z _)

theorem tail_paid (z : Source A o n M L g) (quiet : Static A a H r) (l : a < j) :
    Funded B (o ∘ pull a 1) n M L g j := by
  rcases Nat.lt_or_ge (x+1) j with t|t
  · exact v'.rest_paid z.account t
  intro h u w e
  have y := w.lt
  have b := v'.closed l t w.path
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  exact v'.middle_paid z quiet (by omega) (by omega) w e
end Division


variable {w : Gate A} {plan : Plan w}

structure Labels (w : Gate A) (o p₀ : Nat → Nat) : Prop where
  left : ∀ i, i ≤ w.a → p₀ i = o i
  right : ∀ i, w.a < i → i ≤ w.x → p₀ i = o (push w.a w.d i)

def FrontFunds :=
  ∀ ⦃A B S F : Table⦄ ⦃o p₀ : Nat → Nat⦄ ⦃n M L g c i⦄ ⦃w : Gate A⦄ ⦃plan : Plan w⦄,
    Source A o n M L g → Chart B p₀ n M → Shortest A w.a w.m w.last →
    Assembly plan S F B c → Labels w o p₀ → i ≤ w.x → Funded B p₀ n M L g i

theorem Assembly.finish_funds {b' : Nat → Nat} (v' : Assembly plan S F B c)
    (z : Source A o n M L g)
    (m : Chart B (o ∘ back w c F.n b') n M) (v : Shortest A w.a w.m w.last)
    (e : ∀ j, j ≤ c → b' j = j)
    (t : ∀ i, c < i → Funded S (o ∘ b') n M L g i)
    (r' : FrontFunds) : Account B (o ∘ back w c F.n b') n M L g := by
  have a := v'.before
  have u := w.cut
  have f := v'.width
  have q : Labels w o (o ∘ back w c F.n b') := by
    constructor
    · intro i l
      simp only [Function.comp_apply,back,if_pos l]
    intro i l y
    simp only [Function.comp_apply,back,if_neg (by omega : ¬i ≤ w.a),if_pos (by omega : i < F.n)]
  intro i
  rcases Nat.lt_or_ge w.x i with y|y
  case inr => exact r' z m v v' q y
  rcases Nat.lt_or_ge i F.n with b|b
  · have eq : i = w.x+1 := by omega
    subst i
    exact fun ⦃_ _⦄ h _ => False.elim (v'.spacer_leaf b (h.path.live m.ord))
  refine v'.paste.ins.funded_at ?_ t (by rw [v'.paste.len];exact b)
  intro j
  rcases Nat.lt_or_ge j (c+1) with z'|z'
  · rw [push_left _ z',q.left _ (by omega),Function.comp_apply,e _ (by omega)]
  have z'' : F.n ≤ push (c+1) (F.n-(c+1)) j := by rw [push_right _ z'];omega
  simp only [Function.comp_apply,back,if_neg (show ¬push (c+1) (F.n-(c+1)) j ≤ w.a by omega),
    if_neg (Nat.not_lt.mpr z''),pull_push]

theorem FrontFunds.passes (r' : FrontFunds) : Passes := by
  intro A B o p n M L g w z m v r
  cases r with
  | independent e i => exact w.pays_siblings z v e i m
  | plain p q i u =>
    have h : Assembly p _ _ B w.a := ⟨.inl ⟨rfl,rfl,q,i⟩,u⟩
    apply h.finish_funds z m v (fun _ _ => push_left _ (by omega)) _ r'
    intro j l
    exact (i.funded_iff l (fun _ => rfl)).mp (z.account _)
  | @split S F c K s j p h l e a u =>
    have t : Assembly p S F B c := ⟨.inr ⟨_,_,_,h,l,e,a⟩,u⟩
    exact t.finish_funds z m v (fun _ l => pull_left _ l)
      (fun _ b => e.tail_paid z h.static b) r'

end OneY.Normalization.Table
