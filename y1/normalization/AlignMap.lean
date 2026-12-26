import Reach

/-! # The column map on the infinite arrays of copies -/
namespace OneY.Normalization
open CopyCoordinates RootIndexed
set_option autoImplicit false

structure Matched (C D : Context) (f : Nat → Nat) : Prop where
  cut : f C.y = D.y
  last : f C.x = D.x
  inc : ∀ {i j}, i < j → j ≤ C.x → f i < f j

namespace Matched
variable {C D : Context} {f : Nat → Nat}

def image (C D : Context) (f : Nat → Nat) (i : Nat) : Nat :=
  if i ≤ C.y then f i else D.encode (f (C.source i)) (C.block i)

theorem original (_h : Matched C D f) {i} (hi : i ≤ C.x) :
    image C D f i = f i := by
  unfold image
  split
  · rfl
  · rename_i gt
    have e := C.original_coordinates (Nat.lt_of_not_ge gt) hi
    simp [e.1,e.2,Context.encode]

theorem encoded (_h : Matched C D f) {s} (hs : C.y < s) (hx : s ≤ C.x) (b : Nat) :
    image C D f (C.encode s b) = D.encode (f s) b := by
  have e : ¬ C.encode s b ≤ C.y := by unfold Context.encode; omega
  simp only [image, if_neg e, C.source_encode hs hx, C.block_encode hs hx]

theorem width (h : Matched C D f) (n : Nat) :
    image C D f (C.width n) = D.width n := by
  change image C D f (C.encode C.x n) = _
  rw [h.encoded C.root_lt_last (Nat.le_refl _) n, h.last]
  rfl

theorem le (h : Matched C D f) {i j} (ij : i ≤ j) (hj : j ≤ C.x) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le ij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h.inc hlt hj)

theorem cut_lt (h : Matched C D f) {i} (hi : C.y < i) (hx : i ≤ C.x) : D.y < f i := by
  rw [← h.cut]
  exact h.inc hi hx

theorem le_last (h : Matched C D f) {i} (hi : i ≤ C.x) : f i ≤ D.x := by
  rw [← h.last]
  exact h.le hi (Nat.le_refl _)

theorem move (h : Matched C D f) {i} (hi : i ≤ C.x) (b : Nat) :
    image C D f (C.parentCopy b i) = D.parentCopy b (f i) := by
  rcases Nat.lt_trichotomy i C.y with hl | rfl | hg
  · have e : f i < D.y := h.cut ▸ h.inc hl (Nat.le_of_lt C.root_lt_last)
    rw [C.parentCopy_good b hl, D.parentCopy_good b e, h.original hi]
  · rw [h.cut, C.parentCopy_bad b (Nat.le_refl _),D.parentCopy_bad b (Nat.le_refl _)]
    cases b with
    | zero => simp [h.original (Nat.le_of_lt C.root_lt_last),h.cut]
    | succ b =>
      have hc : C.y+(b+1)*C.length = C.width b := by
        have := C.root_add_length
        rw [Nat.succ_mul]; unfold Context.width; omega
      have hd : D.y+(b+1)*D.length = D.width b := by
        have := D.root_add_length
        rw [Nat.succ_mul]; unfold Context.width; omega
      rw [hc,hd,h.width]
  · rw [C.parentCopy_bad b (Nat.le_of_lt hg),
        D.parentCopy_bad b (Nat.le_of_lt (h.cut_lt hg hi))]
    exact h.encoded hg hi b

private theorem gap (A : Context) {s t b d : Nat}
    (hx : s ≤ A.x) (ht : A.y < t) (h : b < d) :
    A.encode s b < A.encode t d := by
  have e := Nat.mul_le_mul_right A.length (show b+1 ≤ d from h)
  rw [Nat.succ_mul] at e
  have := A.root_add_length
  unfold Context.encode
  omega

theorem strict (h : Matched C D f) {i j} (lt : i < j) :
    image C D f i < image C D f j := by
  by_cases u : j ≤ C.y
  · have := C.root_lt_last
    rw [h.original (by omega : i ≤ C.x),h.original (by omega : j ≤ C.x)]
    exact h.inc lt (by omega)
  have yj := Nat.lt_of_not_ge u
  have ej := C.encode_coordinates yj
  have bj := C.source_bounds j
  by_cases v : i ≤ C.y
  · have := C.root_lt_last
    rw [h.original (by omega : i ≤ C.x), ← ej, h.encoded bj.1 bj.2]
    have := h.inc (by omega : i < C.source j) bj.2
    unfold Context.encode
    omega
  have yi := Nat.lt_of_not_ge v
  have ei := C.encode_coordinates yi
  have bi := C.source_bounds i
  rw [← ei, ← ej, h.encoded bi.1 bi.2, h.encoded bj.1 bj.2]
  rcases Nat.lt_trichotomy (C.block i) (C.block j) with a | a | a
  · exact gap D (h.le_last bi.2) (h.cut_lt bj.1 bj.2) a
  · rw [a] at ei ⊢
    have s : C.source i < C.source j := by
      unfold Context.encode at ei ej
      omega
    exact Nat.add_lt_add_right (h.inc s bj.2) _
  · have e := gap C bj.2 bi.1 a
    rw [ej,ei] at e
    omega

theorem bound (h : Matched C D f) {i n} (lt : i < C.width n) :
    image C D f i < D.width n := by
  rw [← h.width n]
  exact h.strict lt

end Matched
end OneY.Normalization
