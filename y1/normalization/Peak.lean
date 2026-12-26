import Table

/-!
# The maximal bit and decrement of an arbitrary finite table
-/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {A B : Table} {k K p q g i j t x y : Nat}

def Blank (A : Table) (x : Nat) := ∀ ⦃k q i⦄, ¬ A k q i x

/-- First maximize the extraction layer, then the row-root column,
then the nearest strict ancestor on that row. -/
structure Peak (A : Table) (x K g y : Nat) : Prop where
  bit : A K g y x
  high : ∀ {k q i}, A k q i x → k ≤ K ∧ (k = K → q ≤ g) ∧ (k = K → q = g → i ≤ y)

namespace Peak

variable {L r z : Nat}

theorem left (h : Peak A x K g y) : y < x := lt h.bit
theorem root_le (h : Peak A x K g y) : g ≤ y := le h.bit

theorem unique (h : Peak A x K g y) (e : Peak A x L r z) : K = L ∧ g = r ∧ y = z := by
  obtain ⟨a,b,c⟩ := h.high e.bit
  obtain ⟨d,f,u⟩ := e.high h.bit
  have l : L = K := by omega
  subst L
  have s := b rfl
  have t := f rfl
  have m : r = g := by omega
  subst r
  have := c rfl rfl
  have := u rfl rfl
  exact ⟨rfl,rfl,by omega⟩

theorem transport (h : Peak A x K g y)
    (e : ∀ {k q i}, A k q i x ↔ B k q i x) : Peak B x K g y :=
  ⟨e.mp h.bit,fun a => h.high (e.mpr a)⟩

/-- On every row actually used at the parent or to its right, the
parent y is itself an ancestor of x. -/
theorem lower_path (h : Peak A x K g y) (a : A k q j x) (l : q ≤ y) :
    A k q y x := by
  have r := root a
  rcases Nat.eq_or_lt_of_le (h.high a).1 with rfl | lo
  · rcases Nat.eq_or_lt_of_le ((h.high a).2.1 rfl) with rfl | b
    · exact h.bit
    · exact refine h.bit (prior r (root h.bit) b)
  · rcases Nat.eq_or_lt_of_le l with rfl | b
    · exact r
    · have t := layer h.bit lo
      exact refine t (prior r t b)

def dec (A : Table) (x K g y : Nat) : Column := fun k q i =>
  if i < y then A k q i y else A k q i x ∧ ¬ (i = y ∧ k = K ∧ q = g)

theorem dec_left (l : i < y) : dec A x K g y k q i ↔ A k q i y := by simp [dec,l]

theorem dec_right (l : y ≤ i) :
    dec A x K g y k q i ↔ A k q i x ∧ ¬ (i = y ∧ k = K ∧ q = g) := by
  simp [dec,Nat.not_lt.mpr l]

theorem fits (h : Peak A x K g y) : Fits A.bit x (dec A x K g y) := by
  obtain ⟨u,hu⟩ := A.finite
  refine ⟨?_,?_,?_,?_,?_,?_,u,?_⟩
  · intro k q i a
    by_cases l : i < y
    · exact ⟨le ((dec_left l).mp a),Nat.lt_trans l h.left⟩
    · have b := ((dec_right (Nat.le_of_not_lt l)).mp a).1
      exact ⟨le b,lt b⟩
  · intro k q i a l
    by_cases s : i < y
    · exact source ((dec_left s).mp a) l
    · exact source ((dec_right (Nat.le_of_not_lt s)).mp a).1 l
  · intro k q t a b l
    rcases Nat.lt_or_ge t y with lo|lo
    · exact prior ((dec_left (Nat.lt_trans l lo)).mp a) ((dec_left lo).mp b) l
    have e := ((dec_right lo).mp b).1
    rcases Nat.lt_or_ge q y with z|z
    · have g' := (dec_left z).mp a
      rcases Nat.eq_or_lt_of_le lo with rfl|lt'
      · exact g'
      have kl : k < K := by
        have r := h.root_le
        obtain ⟨ma,mi,_⟩ := h.high e
        rcases Nat.eq_or_lt_of_le ma with rfl|s
        · have := mi rfl; omega
        · exact s
      have path := prior (layer h.bit kl) e lt'
      exact trans g' (refine path g')
    · exact prior ((dec_right z).mp a).1 e l
  · intro k q i j a l
    by_cases b : j < y
    · rw [dec_left (Nat.lt_trans l b)]
      exact branch ((dec_left b).mp a) l
    obtain ⟨e,ne⟩ := (dec_right (Nat.le_of_not_lt b)).mp a
    rw [← branch e l]
    rcases Nat.lt_or_ge i y with ly | ly
    · rw [dec_left ly]
      by_cases qy : q ≤ y
      · exact (branch (h.lower_path e qy) ly).symm
      · exact iff_of_false (fun p => qy (Nat.le_trans (le p) (Nat.le_of_lt ly)))
          (fun p => qy (Nat.le_trans (le p) (Nat.le_of_lt ly)))
    · rw [dec_right ly]
      refine and_iff_left ?_
      rintro ⟨rfl,rfl,rfl⟩
      have := (h.high e).2.2 rfl rfl
      omega
  · intro k p q i a b
    rcases Nat.lt_or_ge i y with l | l
    · exact (dec_left l).mpr (refine ((dec_left l).mp a) b)
    · have e := ((dec_right l).mp a).1
      refine (dec_right l).mpr ⟨refine e b,?_⟩
      rintro ⟨rfl,rfl,rfl⟩
      have := (h.high e).2.1 rfl
      have := lt b
      omega
  · intro k L q i a l
    rcases Nat.lt_or_ge i y with z|z
    · exact (dec_left z).mpr (layer ((dec_left z).mp a) l)
    · have e := ((dec_right z).mp a).1
      have := (h.high e).1
      exact (dec_right z).mpr ⟨layer e l,by omega⟩
  · intro k q i a
    rcases Nat.lt_or_ge i y with l|l
    · exact hu ((dec_left l).mp a)
    · exact hu ((dec_right l).mp a).1

def down (h : Peak A x K g y) : Table := A.put x _ h.fits

@[simp] theorem down_n (h : Peak A x K g y) : h.down.n = x+1 := rfl

theorem down_same (h : Peak A x K g y) : Same h.down A x := put_same _

theorem left_iff (h : Peak A x K g y) (l : i < y) : h.down k q i x ↔ A k q i y :=
  (put_last h.fits).trans (dec_left l)

theorem right_iff (h : Peak A x K g y) (l : y ≤ i) :
    h.down k q i x ↔ A k q i x ∧ ¬ (i = y ∧ k = K ∧ q = g) :=
  (put_last h.fits).trans (dec_right l)

end Peak

private theorem exists_last (P : Nat → Prop) (n : Nat) (a : ∃ i, i < n ∧ P i) :
    ∃ i, i < n ∧ P i ∧ ∀ j, j < n → P j → j ≤ i := by
  induction n with
  | zero => obtain ⟨_,e,_⟩ := a; omega
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n,Nat.lt_succ_self _,h,fun _ l _ => Nat.le_of_lt_succ l⟩
    obtain ⟨t,l,g⟩ := a
    have ts : t < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l) (by rintro rfl; contradiction)
    obtain ⟨i,il,hp,b⟩ := ih ⟨t,ts,g⟩
    refine ⟨i,by omega,hp,?_⟩
    intro j e p
    exact b j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ e) (by rintro rfl; contradiction)) p

theorem split_last (A : Table) (x : Nat) : Blank A x ∨ ∃ K g y, Peak A x K g y := by
  by_cases a : ∃ k q i, A k q i x
  · right
    obtain ⟨m,b⟩ := A.finite
    obtain ⟨k,q,i,h⟩ := a
    obtain ⟨K,_,⟨p,j,e⟩,bk⟩ := exists_last (fun u => ∃ q i, A u q i x) m ⟨k,b h,_,_,h⟩
    obtain ⟨g,_,⟨t,f⟩,bg⟩ := exists_last (fun q => ∃ i, A K q i x) x
      ⟨p,Nat.lt_of_le_of_lt (le e) (lt e),_,e⟩
    obtain ⟨y,_,u,by'⟩ := exists_last (fun i => A K g i x) x ⟨t,lt f,f⟩
    refine ⟨_,_,_,u,?_⟩
    intro k' q' i' v
    refine ⟨bk k' (b v) ⟨_,_,v⟩,?_,?_⟩
    · rintro rfl
      exact bg _ (Nat.lt_of_le_of_lt (le v) (lt v)) ⟨_,v⟩
    · rintro rfl rfl
      exact by' _ (lt v) v
  · exact .inl (fun ⦃_ _ _⦄ e => a ⟨_,_,_,e⟩)

end OneY.Normalization.Table
