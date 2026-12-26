import AlgoSearch

/-! # Reverse lexicographic comparison of stored columns -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

theorem Reads.pair (u : Reads A i j h) (v : Reads B i t h') (s : Same A B n)
    (l : i < n) (e : h = h') : A k q i j ↔ B k q i t := by
  rw [u.bit,v.bit,e]
  exact and_congr_left fun _ => ⟨fun z => z.change s.symm l,fun z => z.change s l⟩

theorem Reads.less (u : Reads A i j h) (v : Reads B i t h') (s : Same A B n)
    (l : i < n) (b : B k q i t) (z : ¬A k q i j) : h < h' := by
  exact lt_of_not_ge fun y => z (u.bit.mpr ⟨(at_row b).change s l,(v.high b).trans y⟩)

theorem Column.matches (u : Column A j C) (v : Column B t D) (s : Same A B n)
    (l : n ≤ j) (w : n ≤ t) : Match A j B t n ↔ ∀ i < n, C i = D i := by
  constructor
  · intro g i z
    exact ((u (Nat.lt_of_lt_of_le z l)).shifted (g z)).eq (v (Nat.lt_of_lt_of_le z w))
  intro g k q i z
  exact (u (Nat.lt_of_lt_of_le z l)).pair (v (Nat.lt_of_lt_of_le z w)) s z (g i z)

theorem Shows.same (u : Shows A M n) (v : Shows B M n) : Same A B n := by
  induction n with
  | zero => intro k q i j e;omega
  | succ n ih =>
    have s := ih (u.trim (Nat.le_succ _)) (v.trim (Nat.le_succ _))
    have p := ((u (Nat.lt_succ_self n)).matches (v (Nat.lt_succ_self n)) s
      (Nat.le_refl _) (Nat.le_refl _)).mpr fun _ _ => rfl
    intro k q i j z
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ z) with rfl|b
    · exact p.all
    exact s b

def cmp (C D : Col) (n : Nat) : Ordering :=
  let i := last n (fun j => C j ≠ D j)
  if i = n then .eq else if C i < D i then .lt else .gt

theorem cmp_match (u : Column A j C) (v : Column B t D)
    (l : n ≤ j) (w : n ≤ t) (e : Match A j B t n) : cmp C D n = .eq := by
  have h : ∀ i < n, ¬ C i ≠ D i := fun i z a =>
    a (((u (Nat.lt_of_lt_of_le z l)).shifted (e z)).eq (v (Nat.lt_of_lt_of_le z w)))
  simp [cmp,last_miss h]

theorem cmp_short (u : Column A j C) (v : Column B t D) (s : Same A B n)
    (l : n ≤ j) (w : n ≤ t) (e : Short A j B t n) :
    cmp C D n = .lt ∧ cmp D C n = .gt := by
  obtain ⟨i,k,q,b,p,a,g⟩ := e
  have h := (u (Nat.lt_of_lt_of_le b l)).less (v (Nat.lt_of_lt_of_le b w)) s b p a
  have z : ∀ j, i < j → j < n → C j = D j := fun j y r =>
    ((u (Nat.lt_of_lt_of_le r l)).shifted (g y r)).eq (v (Nat.lt_of_lt_of_le r w))
  have f := last_eq (P:=fun j => C j ≠ D j) b (ne_of_lt h) (fun j y r x => x (z j y r))
  have d := last_eq (P:=fun j => D j ≠ C j) b (ne_of_gt h) (fun j y r x => x (z j y r).symm)
  simp only [cmp,f,d,if_neg (Nat.ne_of_lt b),if_pos h,if_neg (not_lt_of_ge h.le),and_self]

theorem cmp_iff (u : Column A j C) (v : Column B t D) (s : Same A B n)
    (l : n ≤ j) (w : n ≤ t) :
    (cmp C D n = .eq ↔ Match A j B t n) ∧
    (cmp C D n = .lt ↔ Short A j B t n) ∧
    (cmp C D n = .gt ↔ Short B t A j n) := by
  rcases compare_cols A j B t n with h|h|h
  · simp [cmp_match u v l w h,h,show ¬ Short A j B t n from fun z => z.miss h,
      show ¬ Short B t A j n from fun z => z.miss h.symm]
  · simp [(cmp_short u v s l w h).1,h.miss,h.asymm s,h]
  simp [(cmp_short v u s.symm w l h).2,show ¬ Match A j B t n from fun z => h.miss z.symm,
    h.asymm s.symm,h]

end OneY.Normalization.Machine
