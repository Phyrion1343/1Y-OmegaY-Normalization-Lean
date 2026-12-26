import AlgoIncrement
import ScanPath

/-! # The mass formula recovers the original digits -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

/-- Carrying at the peak subtracts exactly one, even across extraction
layers. Terms to the right are unchanged. -/
theorem value_lower (u : Shows A M x) (w : Weights M P x)
    (v : Column A x C) (p : Peak A x K r y) :
    value P x C = value P x (lower M x C) + 1 := by
  have g : value P y C = value P y (clip (M y) (key K r)) := by
    apply value_eq
    intro i l
    have s := Nat.lt_trans l p.left
    rw [(v s).eq (peak_lead u p l),w.cap s]
    rfl
  have f : value P y (lower M x C) = value P y (M y) := by
    apply value_col
    intro i l
    simp only [lower,v.peak_eq p,if_pos l]
  have a : lower M x C y = prev M y (key K r) := lower_at u p (lower_column u v p)
  have z : value P (y+1) C = value P (y+1) (lower M x C) + 1 := by
    rw [value_next,value_next,g,f,a,(v p.left).edge p.edge]
    exact w.step p.left ((u.row p.left).mp (at_row p.bit))
  suffices ∀ j, y+1 ≤ j → value P j C = value P j (lower M x C) + 1 from
    this _ p.left
  intro j l
  induction l with
  | refl => exact z
  | @step j b ih =>
    change y < j at b
    have g' : lower M x C j = C j := by
      simp only [lower,v.peak_eq p,if_neg (by omega : ¬ j < y),if_neg (by omega : j ≠ y)]
    rw [Nat.succ_eq_add_one,value_next,value_next,ih,g']
    omega

theorem value_blank (v : Column A x C) (p : Blank A x) (w : Weights M P x) :
    value P x C = 1 := by
  have z := v.blank.mpr p
  have a : ∀ i < x, P i (C i) = 0 := fun i l => by
    have b : C i = ⊥ := le_antisymm ((le_top C l).trans_eq z) bot_le
    rw [b,w.bot l]
  rw [value,sum_eq_zero (fun i y => a i (mem_range.mp y)),Nat.add_zero]

open ZeroY (Expr)

theorem value_snoc {s : Expr} (b : 0 < length s)
    (u : Shows (code s) M (length s)) (w : Weights M P (length s))
    (v : Column (code (snoc s b n)) (length s) C) : value P (length s) C = n+1 := by
  induction n generalizing C with
  | zero => exact value_blank v (snoc_blank b) w
  | succ n ih =>
    obtain ⟨K,r,y,p,h⟩ := snoc_down b n
    have z := u.change (snoc_pre b (n+1)) le_rfl
    have e := lower_column z v p
    rw [h] at e
    rw [value_lower z w v p,ih e]

theorem value_end {s : Expr} (l : length s = x+1)
    (u : Shows (code s) M x) (w : Weights M P x) (v : Column (code s) x C) :
    value P x C = digit s x := by
  rcases Nat.eq_zero_or_pos x with rfl|b
  · simp [value_zero,digit,length_one s l]
  obtain ⟨n,e,t⟩ := snoc_split l b
  have h : length (s.take x) = x := by
    have z := congrArg length t
    rw [snoc_len,l] at z
    omega
  have y := u.change (take_same (code s) x) le_rfl
  rw [←code_take] at y
  have f : Column (code (snoc (s.take x) e n)) (length (s.take x)) C := by
    rw [h,←t];exact v
  have z := value_snoc e (M:=M) (P:=P) (by rwa [h]) (by rwa [h]) f
  rw [h] at z
  rw [z]
  have d : digit s x = n+1 := by
    conv => lhs;arg 1;rw [t]
    change ((s.take x).values ++ [n+1])[x]?.getD 1 = n+1
    change (s.take x).values.length = x at h
    generalize (s.take x).values = z' at h ⊢
    rw [← h]
    simp
  exact d.symm

theorem value_digit {s : Expr} (l : x < length s)
    (u : Shows (code s) M x) (w : Weights M P x) (v : Column (code s) x C) :
    value P x C = digit s x := by
  have e : length (s.take (x+1)) = x+1 := by
    change (s.values.take (x+1)).length = x+1
    rw [List.length_take,min_eq_left (show x+1 ≤ s.values.length from l)]
  have r : Same (code (s.take (x+1))) (code s) (x+1) := by
    rw [code_take];exact take_same _ _
  have y := value_end e (u.change (r.restrict (Nat.le_succ _)) le_rfl) w
    (v.change r (Nat.lt_succ_self _))
  rw [y]
  unfold digit
  change (s.values.take (x+1))[x]?.getD 1 = _
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self _)]

end OneY.Normalization.Machine
