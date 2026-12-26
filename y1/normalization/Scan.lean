import ScanPath

/-!
# Executable standardness and local reachability

The scan starts with a chosen last digit increased by one. After
expanding to the required width, the first mismatch either refutes
reachability or gives a new, strictly longer matching prefix.
-/
namespace OneY.Normalization
open Numeric
open ZeroY (Expr ExprLt SeqLt)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def compute (s : Expr) (k : Nat) : Expr :=
  ⟨expandValuesCompute s.values s.legal k,
   by rw [← expandValues_eq_compute]; exact expandValues_legal _ _ _⟩

theorem compute_eq (s : Expr) (k : Nat) : compute s k = expand s k :=
  Expr.ext (expandValues_eq_compute _ _ _).symm

variable {s t : Expr} {i : Nat}

theorem raised_shape (hi : 0 < i) (hs : i < s.values.length) :
    (raised s i hi hs).values.length - 1 = i ∧
    digit (raised s i hi hs) i = digit s i + 1 := by
  have e : (s.values.take i).length = i := by simp [Nat.le_of_lt hs]
  constructor
  · simp [raised,ended,e]
  · change ((s.values.take i ++ [digit s i+1])[i]?).getD 1 = _
    simp [e]

theorem raised_wide (hi : 0 < i) (hs : i < s.values.length) :
    s.values.length ≤ (expand (raised s i hi hs) (s.values.length-i)).values.length ∧
    Matches s (expand (raised s i hi hs) (s.values.length-i)) (i+1) := by
  let t := raised s i hi hs
  let k := s.values.length-i
  obtain ⟨len,tail⟩ := raised_shape hi hs
  change t.values.length-1 = i at len
  change digit t i = digit s i+1 at tail
  have ne : findBadRoot t.values t.legal (t.values.length-1) ≠ none := by
    intro hn
    have e := ofSequence_rootsOne t.values t.legal _
      ((findBadRoot_none_iff _ _ _).mp hn)
    change digit t (t.values.length-1) = 1 at e
    rw [len,tail] at e
    have := digit_pos s i
    omega
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp ne
  have bad := (findBadRoot_sound t.values t.legal _ hz).2
  have hy : z.column < t.values.length-1 :=
    (rows (layers (rootedSequence t.values t.legal) z.layer).row z.row).forest.parent_left bad.1
  have w : s.values.length ≤ (expand t k).values.length := by
    change s.values.length ≤ (expandValues _ _ _).length
    rw [expandValues_of_badRoot _ _ _ hz, reconstructedValues_length]
    have : k ≤ k * (t.values.length-1-z.column) :=
      Nat.le_mul_of_pos_right _ (by omega)
    unfold k at *
    omega
  refine ⟨w, Matches.succ (t:=expand t k) ?_ hs (Nat.lt_of_lt_of_le hs w) ?_⟩
  · intro j hj
    rw [show (expand t k).values[j]? = t.values[j]? from
      expandValues_prefix t.values t.legal k (by omega)]
    change s.values[j]? = (s.values.take i ++ [digit s i+1])[j]?
    rw [List.getElem?_append_left (by simp [Nat.le_of_lt hs,hj])]
    simp [hj]
  · have seam := expandValues_first_seam_succ t.values t.legal k hz (by unfold k; omega)
    change digit (expand t k) (t.values.length-1) + 1 = digit t (t.values.length-1) at seam
    rw [len,tail] at seam
    omega

def ceiling (s : Expr) (i : Nat) (hi : 0 < i) (hs : i < s.values.length) : Expr :=
  (compute (raised s i hi hs) (s.values.length-i)).take s.values.length

theorem ceiling_spec (hi : 0 < i) (hs : i < s.values.length) :
    (ceiling s i hi hs).values.length = s.values.length ∧
    Matches s (ceiling s i hi hs) (i+1) ∧
    (ExpansionPath (raised s i hi hs) s ↔ ExpansionPath (ceiling s i hi hs) s) := by
  obtain ⟨width,agree⟩ := raised_wide hi hs
  unfold ceiling
  rw [compute_eq]
  refine ⟨?_,?_,?_⟩
  · simp only [Expr.take,List.length_take,Nat.min_eq_left width]
  · intro j hj
    change _ = ((expand (raised s i hi hs) (s.values.length-i)).values.take s.values.length)[j]?
    rw [List.getElem?_take_of_lt (by omega)]
    exact agree j hj
  · constructor
    · intro h
      have ne : raised s i hi hs ≠ s := by
        intro e
        have l := raised_gt s i hi hs
        rw [e] at l
        exact ZeroY.exprLt_irrefl s l
      exact path_cut (path_via_copy h ne _ width) _ (Nat.le_refl _)
    · intro h
      exact (ExpansionPath.single _ _).trans ((path_take _ _).trans h)

def scan (s : Expr) : Nat → Nat → Expr → Bool
  | 0, _, _ => true
  | k+1, i, t =>
    if h : 0 < i ∧ i < s.values.length then
      if digit s i = digit t i then scan s k (i+1) t
      else if digit s i < digit t i then scan s k (i+1) (ceiling s i h.1 h.2)
      else false
    else false

theorem scan_iff (s : Expr) (k i : Nat) (t : Expr) (hi : 0 < i) (hk : i+k = s.values.length)
    (len : t.values.length = s.values.length) (m : Matches s t i) :
    scan s k i t = true ↔ ExpansionPath t s := by
  induction k generalizing i t with
  | zero =>
    have e : s = t := by
      have eq := m.take
      rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at eq
      exact Expr.ext eq
    rw [scan,e]
    exact iff_of_true rfl (.refl _)
  | succ k ih =>
    have hs : i < s.values.length := by omega
    have ht : i < t.values.length := by omega
    rw [scan,dif_pos (And.intro hi hs)]
    by_cases e : digit s i = digit t i
    · rw [if_pos e]
      exact ih _ _ (by omega) (by omega) len (m.succ hs ht e)
    rw [if_neg e]
    by_cases l : digit s i < digit t i
    · rw [if_pos l]
      obtain ⟨w,ag,eq⟩ := ceiling_spec hi hs
      rw [ih _ _ (by omega) (by omega) w ag,← eq]
      have p := reaches_raised m hi hs ht l
      refine ⟨fun hp => p.trans hp, fun hp => common_path p hp ?_⟩
      exact SeqLt.asymm (raised_gt s i hi hs)
    · rw [if_neg l]
      exact iff_of_false (by decide) (fun h => path_not_lt h (m.flip.lt ht hs (by omega)))


def afterRaise (s : Expr) (i : Nat) (hi : 0 < i) (hs : i < s.values.length) : Bool :=
  scan s (s.values.length-(i+1)) (i+1) (ceiling s i hi hs)

theorem afterRaise_iff (hi : 0 < i) (hs : i < s.values.length) :
    afterRaise s i hi hs = true ↔ ExpansionPath (raised s i hi hs) s := by
  obtain ⟨len,m,e⟩ := ceiling_spec hi hs
  exact (scan_iff _ _ _ _ (by omega) (by omega) len m).trans e.symm

def isStandard (s : Expr) : Bool :=
  if h : 1 < s.values.length then afterRaise s 1 (by decide) h else true

theorem first_one (s : Expr) (h : 0 < s.values.length) : s.values.take 1 = [1] := by
  rcases s.legal.2 with e | e
  · simp [e] at h
  · cases hv : s.values <;> simp [hv] at e ⊢
    exact e

theorem standard_iff (s : Expr) : isStandard s = true ↔ Generated s := by
  rw [isStandard]
  split
  next hs =>
    have h := raised_gt s 1 (by decide) hs
    have e : raised s 1 (by decide) hs = Expr.seed (digit s 1) := by
      apply Expr.ext
      change s.values.take 1 ++ _ = _
      rw [first_one _ (by omega)]
      rfl
    rw [e] at h
    rw [afterRaise_iff, e]
    refine ⟨fun hp => ⟨_,hp⟩, fun g => path_of_strictDescent ?_⟩
    exact (generated_exprLt_iff wf ⟨s,g⟩ ⟨Expr.seed (digit s 1),digit s 1,.refl _⟩).mp h
  next hs =>
    refine iff_of_true rfl ⟨1,?_⟩
    have e : (Expr.seed 1).take s.values.length = s := by
      apply Expr.ext
      by_cases l : s.values.length = 0
      · rw [l,List.eq_nil_of_length_eq_zero l]
        rfl
      · have e := first_one s (by omega)
        rw [List.take_of_length_le (by omega)] at e
        rw [e]
        rfl
    exact e ▸ path_take _ _

end OneY.Normalization

#print axioms OneY.Normalization.standard_iff
#print axioms OneY.Normalization.afterRaise_iff
