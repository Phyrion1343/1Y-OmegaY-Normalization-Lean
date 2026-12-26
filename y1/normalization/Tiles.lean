import Slide

/-!
# A complete one-step rule on finite auxiliary tables

B includes the lowered seam just beyond the end of the actual output.
That extra column makes the n=0 case and the prefix nesting uniform.
-/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B C D : Table} {y x K g n m b i q k : Nat}

abbrev border (x y n : Nat) := x + n*(x-y)

theorem border_succ (l : y < x) (b : Nat) : border x y b = y+(b+1)*(x-y) := by
  unfold border; rw [Nat.succ_mul]; omega

theorem border_mono (x y : Nat) (l : m ≤ n) : border x y m ≤ border x y n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _

theorem border_strict (yx : y < x) (l : m < n) : border x y m < border x y n :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right l (by omega : 0 < x-y)) _

theorem border_ge (x y n : Nat) : x ≤ border x y n := Nat.le_add_right _ _

structure Tiles (A B : Table) (y x n : Nat) : Prop where
  start : Same B A (x+1)
  block : ∀ b, b ≤ n → Slide A B y (b*(x-y)) (x+1)

namespace Tiles
theorem initial (A : Table) (y x : Nat) : Tiles A A y x 0 := by
  refine ⟨Same.refl _ _,?_⟩
  intro b l
  have f : Stretch.shift y (b*(x-y)) = Stretch.one := by
    have e : b = 0 := by omega
    subst b
    rw [Nat.zero_mul]
    have u : push y 0 = id := by funext i; simp
    have d : pull y 0 = id := by funext i; simpa using pull_push y 0 i
    unfold Stretch.shift Stretch.one
    congr
  unfold Slide
  rw [f]
  exact Packed.one _ _

theorem earlier (h : Tiles A B y x n) (e : Same C B (border x y n+1)) :
    Tiles A C y x n := by
  refine ⟨(e.restrict (Nat.succ_le_succ (border_ge x y n))).trans h.start,?_⟩
  intro b l
  apply Packed.same (h.block b l) e.symm
  intro j t
  have w := border_mono x y l
  change push y (b*(x-y)) j < _
  unfold push; unfold border at *; split <;> omega

theorem restrict (h : Tiles A B y x n) (l : m ≤ n) : Tiles A B y x m :=
  ⟨h.start,fun b g => h.block b (Nat.le_trans g l)⟩

theorem next (h : Tiles A B y x n) (l : y < x)
    (a : ∀ {k q i}, i < y → (A k q i x ↔ A k q i y)) :
    ∃ C : Table, Same C B (border x y n+1) ∧ Tiles A C y x (n+1) ∧
      C.n = border x y (n+1)+1 := by
  have pre := h.start.restrict (show y ≤ x+1 by omega)
  have e : ∀ {k q i}, i < y → (B k q i (y+(n+1)*(x-y)) ↔ A k q i y) := by
    intro k q i iy
    rw [← border_succ l]
    by_cases u : q ≤ i
    · have c := shift_image (k:=k) (i:=i) (q:=q) (h.block n (Nat.le_refl _)) (Nat.lt_succ_self _)
      rw [push_left _ iy,push_left _ (Nat.lt_of_le_of_lt u iy),
          push_right _ (Nat.le_of_lt l)] at c
      exact c.trans (a iy)
    · exact iff_of_false (fun p => u (le p)) (fun p => u (le p))
  obtain ⟨C,c,t,w⟩ := extend_slide pre l e
  rw [← border_succ l] at c
  have g := h.earlier c
  refine ⟨C,c,⟨g.start,?_⟩,w⟩
  intro b hb
  rcases Nat.eq_or_lt_of_le hb with rfl|lt
  · exact t
  · exact g.block b (Nat.le_of_lt_succ lt)

theorem agree (h : Tiles A B y x n) (g' : Tiles A C y x n) (l : y < x) :
    Same B C (border x y n+1) := by
  induction n with
  | zero =>
    simp only [border,Nat.zero_mul,Nat.add_zero]
    exact h.start.trans g'.start.symm
  | succ n ih =>
    have t := ih (h.restrict (Nat.le_succ _)) (g'.restrict (Nat.le_succ _))
    rw [border_succ l] at t
    exact slide_same (h.block (n+1) (Nat.le_refl _)) (g'.block (n+1) (Nat.le_refl _)) l t

end Tiles

theorem Peak.build (h : Peak A x K g y) (n : Nat) :
    ∃ B : Table, Tiles h.down B y x n ∧ B.n = border x y n+1 := by
  induction n with
  | zero =>
    exact ⟨_,Tiles.initial _ _ _,by simp [border]⟩
  | succ n ih =>
    obtain ⟨B,t,_⟩ := ih
    obtain ⟨C,_,g',w⟩ := t.next h.left (fun l => (h.left_iff l).trans (h.down_same h.left).symm)
    exact ⟨C,g',w⟩

/-- No step is allowed out of the empty table. -/
inductive Goes : Table → Table → Prop
  | pop {A : Table} {x} (width : A.n = x+1) (last : Blank A x) :
      Goes (A.take x) A
  | copy {A B : Table} {x K g y n} (width : A.n = x+1)
      (p : Peak A x K g y) (t : Tiles p.down B y x n) (wide : border x y n ≤ B.n) :
      Goes (B.take (border x y n)) A

theorem Peak.move (h : Peak A x K g y) (w : A.n = x+1) (n : Nat) :
    ∃ B, Goes B A ∧ B.n = border x y n ∧
      ∃ C, Tiles h.down C y x n ∧ Same B C (border x y n) := by
  obtain ⟨C,t,e⟩ := h.build n
  have v : border x y n ≤ C.n := by omega
  exact ⟨_,.copy w h t v, Nat.min_eq_left v, C,t,take_same _ _⟩

theorem goes_take (w : A.n = x+1) : Goes (A.take x) A := by
  rcases split_last A x with b|⟨K,g,y,p⟩
  · exact .pop w b
  · have e := p.move w 0
    simp only [border,Nat.zero_mul,Nat.add_zero] at e
    obtain ⟨B,t,l,C,h,c⟩ := e
    have et : A.take x = B :=
      take_eq ((c.trans (h.start.restrict (Nat.le_succ _))).trans p.down_same).symm (by omega) l
    rw [et]; exact t

end OneY.Normalization.Table
