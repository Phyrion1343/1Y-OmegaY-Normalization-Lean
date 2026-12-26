import Insertion

/-! # Cutting a slide at unused slots, including both sides of the seam -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C D V W Z : Table} {k q i j m n d e x y z K g : Nat}

/-- Exact preservation of the whole subtable on the selected columns. -/
def Restricts (A B : Table) (f : Stretch) : Prop :=
  ∀ ⦃k q i j⦄, B k (f q) (f i) (f j) ↔ A k q i j

theorem Restricts.refl (A : Table) : Restricts A A Stretch.one :=
  fun ⦃_ _ _ _⦄ => Iff.rfl

theorem Ins.restricts (h : Ins A B m d) : Restricts A B (Stretch.shift m d) := by
  intro k q i j
  by_cases t : j < A.n
  · exact h.image t
  · have u : B.n ≤ push m d j := by
      rw [h.width,push_right _ (Nat.le_trans h.size (Nat.le_of_not_lt t))]; omega
    exact iff_of_false (fun e => Nat.not_le.mpr (bound e) u) (fun e => t (bound e))

theorem Ins.rel (h : Ins A B m d) :
    B k (push m d q) (push m d i) (push m d j) ↔ A k q i j := h.restricts (k:=k) (q:=q) (i:=i) (j:=j)

theorem pull_square {f r : Stretch}
    (square : ∀ t, r (push y d t) = push z e (f t))
    (left : f y = z) (after : z ≤ r y) (i : Nat) :
    pull z e (r i) = f (pull y d i) := by
  have x := square y
  rw [push_base,left,push_base] at x
  rcases Nat.lt_or_ge i y with l|l
  · have a := square i
    have b : f i < z := left ▸ f.strict l
    rw [push_left _ l,push_left _ b] at a
    rw [a,pull_left _ (Nat.le_of_lt b),pull_left _ (Nat.le_of_lt l)]
  rcases Nat.lt_or_ge i (y+d) with u|u
  · have b := r.strict u
    rw [pull_gap l (Nat.le_of_lt u),left,pull_gap (Nat.le_trans after (r.mono l)) (by omega)]
  · have a := square (pull y d i)
    rw [push_pull u] at a
    rw [a,pull_push]

theorem cut_slide {f r : Stretch} (a : Restricts A B f) (b : Restricts V W r)
    (t : Slide B W z e n) (size : ∀ j, j < x → f j < n)
    (square : ∀ i, r (push y d i) = push z e (f i))
    (left : f y = z) (after : z ≤ r y) : Slide A V y d x := by
  have end' := square y
  rw [push_base,left,push_base] at end'
  apply slide_of_fields
  · intro k q i j l
    rw [← b,square,square,square,shift_image t (size j l),a]
  · intro k q i j l u s h
    have g : z ≤ r i := Nat.le_trans after (r.mono s)
    have p : r i < z+e := end' ▸ r.strict h
    have v : z < f j := left ▸ f.strict u
    rw [← b,← b,square,end',shift_middle t (size j l) v g p,pull_square square left after,← left,a]
  · intro k q i j l _ u s h
    have g : z ≤ r q := Nat.le_trans after (r.mono s)
    have p : r q < z+e := end' ▸ r.strict h
    rw [← b,← b,square,square,end',shift_extra t (size j l) (f.strict u) g p,← left,a]

theorem slide_free_after (t : Slide B W y d n) (a : Free B m e) (l : y < m)
    (b : W.n ≤ n+d) : Free W (m+d) e := by
  intro k q i j u v s z
  have r := bound z
  have c : m ≤ i-d := by omega
  have h : y < j-d := by omega
  have ii : i = push y d (i-d) := by rw [push_right _ (by omega : y ≤ i-d)]; omega
  have jj : j = push y d (j-d) := by rw [push_right _ (by omega : y ≤ j-d)]; omega
  have w := lt z
  rw [ii,jj] at z
  have p : pull y d (push y d (i-d)) < j-d := by rw [pull_push]; omega
  have f := (t (by omega : j-d < n) p).mp z
  change _ ∧ B k (pull y d q) (pull y d (push y d (i-d))) (j-d) at f
  rw [pull_push] at f
  exact a c (by omega) (by omega) f.2

namespace Ins
variable (h : Ins A B m d) (l : m ≤ x) (p : Peak A x K g y)
variable (w : Virtual (h.peak l p) W)
include h l p w

theorem free_virtual : Free W m d := by
  have a := (h.down l p).free
  intro k q i j u v s z
  have ww := w.width
  have b := bound z
  rcases Nat.lt_or_ge j (x+d+1) with t|t
  · exact a u v s ((w.start t).mp z)
  let r := push m d y
  let L := x+d-r
  have rx : r < x+d := (h.peak l p).left
  have e : r+L = x+d := Nat.add_sub_of_le (Nat.le_of_lt rx)
  have f : r < j-L := by omega
  have j' : j-L < x+d+1 := by change W.n = x+d+L+1 at ww; omega
  have g' := le z
  rw [show j = push r L (j-L) by rw [push_right _ (Nat.le_of_lt f)]; omega] at z
  rcases Nat.lt_or_ge i r with c|c
  · have iq : q < r := by omega
    have b' := shift_image (k:=k) (i:=i) (q:=q) w.packed j'
    change W k (push r L q) (push r L i) (push r L (j-L)) ↔ _ at b'
    rw [push_left _ iq,push_left _ c] at b'
    have : r < m ∨ m+d ≤ r := push_out _ _ _
    exact h.free u v (by omega) (b'.mp z)
  · have z' := ((shift_middle w.packed j' f c (by change i < r+L; omega)).mp z).1
    change W k q i (r+L) at z'
    rw [e] at z'
    exact a u v (by omega) ((w.start (Nat.lt_succ_self _)).mp z')

theorem first : ∃ Z, Ins Z W m d ∧ Same Z p.down (x+1) := by
  obtain ⟨Z,t⟩ := (h.free_virtual l p w).omit (by rw [w.width]; omega)
  refine ⟨Z,t,?_⟩
  intro k q i j a
  have b := push_strict m d a
  rw [push_right _ (by omega : m ≤ x+1)] at b
  rw [← t.rel,← (h.down l p).rel]
  exact w.start (by omega)

theorem inside_virtual (a : m ≤ y) : ∃ V, Virtual p V ∧ Ins V W m d := by
  obtain ⟨V,t,s⟩ := h.first l p w
  have wy := push_right d a
  have wx := push_right d l
  have z := w.width
  have u := t.width
  rw [wy] at z
  have yx := p.left
  refine ⟨V,⟨by omega,s,?_⟩,t⟩
  apply cut_slide h.restricts t.restricts w.packed
  · intro j b; change push m d j < x+d+1
    unfold push; split <;> omega
  · intro i
    change push m d (push y (x-y) i) =
      push (push m d y) (x+d-push m d y) (push m d i)
    rw [wy]
    unfold push; repeat' split
    all_goals omega
  · rfl
  · exact Nat.le_refl _

theorem outside_first (a : y < m) :
    ∃ Z, Ins Z W m d ∧ Same Z p.down (x+1) ∧ Slide B Z y (x-y) (x+d+1) := by
  obtain ⟨Z,t,s⟩ := h.first l p w
  refine ⟨Z,t,s,?_⟩
  apply cut_slide (Restricts.refl B) t.restricts w.packed
  · exact fun _ b => b
  · intro i
    change push m d (push y (x-y) i) =
      push (push m d y) (x+d-push m d y) i
    rw [push_left _ a]
    unfold push; repeat' split
    all_goals omega
  · exact (push_left _ a).symm
  · exact Nat.le_refl _

end Ins

namespace Ins
theorem outside_virtual (h : Ins A B m d) (l : m ≤ x) (p : Peak A x K g y)
    (w : Virtual (h.peak l p) W) (a : y < m) :
    ∃ V Z, Virtual p V ∧ Ins Z W m d ∧ Ins V Z (m+(x-y)) d ∧
      Slide B Z y (x-y) (x+d+1) := by
  obtain ⟨Z,t,s,b⟩ := h.outside_first l p w a
  have ww := w.width
  rw [push_left _ a] at ww
  have zw := t.width
  obtain ⟨V,r⟩ := (slide_free_after b h.free a (by omega)).omit (by omega)
  have vw := r.width
  refine ⟨V,Z,⟨by omega,?_,?_⟩,t,r,b⟩
  · exact (r.same.symm.restrict (by omega)).trans s
  · apply cut_slide h.restricts r.restricts b
    · intro j u; change push m d j < x+d+1
      unfold push; split <;> omega
    · intro i
      change push (m+(x-y)) d (push y (x-y) i) = push y (x-y) (push m d i)
      unfold push; repeat' split
      all_goals omega
    · exact push_left _ a
    · change y ≤ push (m+(x-y)) d y
      rw [push_left _ (by omega : y < m+(x-y))]
      exact Nat.le_refl _

end Ins

end OneY.Normalization.Table
