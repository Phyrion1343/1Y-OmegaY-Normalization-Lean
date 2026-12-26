import CopyLinks

/-! # Lower the last column on the right until its control edge matches -/
namespace OneY.Normalization
open RootGeometry Numeric RootIndexed CopyCoordinates
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem before_parent {F : ParentForest} {i j p : Nat} (a : F.Ancestor i j)
    (h : F.parent j = some p) : i = p ∨ F.Ancestor i p := by
  cases a with
  | direct e => exact Or.inl (Option.some.inj (e.symm.trans h))
  | step a e =>
    have g := Option.some.inj (e.symm.trans h)
    subst p
    exact Or.inr a

/-- At the controlling row the new seam is a copy of the old bad root.
All its old strict ancestors are retained, even on this row. -/
theorem same_row_seam {a : RootedRow} {K d x y : Nat} (h : BadAt a K d x y)
    {i : Nat} (path : ((originalMountain a K).row d).Ancestor i y) :
    Link (expandedMountain a h K) (control a K d x) i x := by
  let C := badCoordinates a h
  have yx : y < x := C.root_lt_last
  have iy := path.lt
  have he : (originalMountain a K).rootAt d x = (originalMountain a K).rootAt d y :=
    (originalMountain a K).rootAt_of_parent h.1
  have ri : (originalMountain a K).rootAt d y = (originalMountain a K).rootAt d i :=
    ParentForest.root_eq_of_ancestor path
  have qr := (originalMountain a K).rootAt_le d i
  have hy : C.parentCopy 1 y = x := by
    rw [C.parentCopy_bad 1 (show C.y ≤ y from Nat.le_refl _),Nat.one_mul]
    exact C.root_add_length
  have hi : C.parentCopy 1 i = i := C.parentCopy_good _ iy
  have hq : C.parentCopy 1 ((originalMountain a K).rootAt d y) =
      (originalMountain a K).rootAt d y :=
    C.parentCopy_good _ (show (originalMountain a K).rootAt d y < y by omega)
  have ht := copied_link h (k:=K) (fun lt => False.elim ((Nat.lt_irrefl _) lt))
    (Nat.le_of_lt yx) (fun _ => by omega) path 1
  unfold control
  rw [he]
  change Link _ (C.parentCopy 1 _) (C.parentCopy 1 i) (C.parentCopy 1 y) at ht
  rwa [hi,hy,hq] at ht

theorem BadAt.final {a : RootedRow} {K d x y k r p : Nat} (bad : BadAt a K d x y)
    (hp : ((originalMountain a k).row r).parent x = some p) :
    k ≤ K ∧ (k = K → r ≤ d) := by
  constructor
  · apply Nat.le_of_not_lt
    intro le
    have hv := layers_value_antitone a (show K+1 ≤ k from le) x
    rw [badAt_next_layer_one bad] at hv
    have pos := (layers a k).positive x
    have hn := (layers a k).row.parent_none_of_one
      (show (layers a k).row.value x = 1 by omega)
    have h0 : (originalMountain a k).height x ≤ 0 :=
      ((originalMountain a k).parent_none_iff _ _).mp hn
    have hr := (originalMountain a k).parent_source hp
    omega
  · rintro rfl
    have hh : (originalMountain a k).height x = d+1 := (badAt_height_and_top bad).1
    have := (originalMountain a k).parent_source hp
    omega

theorem BadAt.bound_path {a : RootedRow} {K d x y k r p : Nat} (bad : BadAt a K d x y)
    (path : ((originalMountain a k).row r).Ancestor p x) :
    k ≤ K ∧ (k = K → r ≤ d) := by
  obtain ⟨t,ht⟩ := (originalMountain a k).parent_exists r x (height_from_ancestor path)
  exact BadAt.final bad ht

section
variable {a a' : RootedRow} {K K' d d' x x' y y' : Nat}
    {h : BadAt a K d x y} {h' : BadAt a' K' d' x' y'} {f : Nat → Nat}

/-- The only edge of the left diagram that can require the *top*
controlling row on the right is itself the control edge of the left. -/
theorem force_control (bad : BadAt a K d x y) (bad' : BadAt a' K' d' x' y')
    (covering : Maps (originalMountain a) (originalMountain a') f (x+1))
    (inc : ∀ {i j}, i < j → j ≤ x → f i < f j) (last : f x = x')
    {r p} (hp : ((originalMountain a K').row r).parent x = some p)
    (eq : (originalMountain a' K').rootAt d' x' = f ((originalMountain a K').rootAt r x)) :
    K = K' ∧ r = d := by
  obtain ⟨u,ht,hu⟩ := Maps.exact_parent (k:=K) (@covering) (Nat.lt_succ_self _)
    (show ((originalMountain a K).row d).parent x = some y from bad.1)
  rw [last] at ht hu
  have hl := BadAt.bound_path bad' ht
  have hr := BadAt.final bad hp
  have same : K = K' := by omega
  subst K'
  refine ⟨rfl, ?_⟩
  apply Nat.le_antisymm (hr.2 rfl)
  apply Nat.le_of_not_lt
  intro lt
  have hh := (originalMountain a K).parent_source
    (show ((originalMountain a K).row d).parent x = some y from bad.1)
  have e := inc ((originalMountain a K).rootAt_strict_mono lt (Nat.le_of_lt hh))
    ((originalMountain a K).rootAt_le _ _)
  rw [← eq,← hu] at e
  have gt := row_below_of_root_lt e
  have := hl.2 rfl
  omega

theorem no_alignment (bad : BadAt a K d x y) (bad' : BadAt a' K' d' x' y')
    (covering : Maps (originalMountain a) (originalMountain a') f (x+1))
    (inc : ∀ {i j}, i < j → j ≤ x → f i < f j) (last : f x = x')
    (ne : ¬Aligned bad bad' f) :
    Maps (originalMountain a) (expandedMountain a' bad') f (x+1) := by
  intro k r c p hc hp
  have cx : c ≤ x := by omega
  rcases Nat.eq_or_lt_of_le cx with eq | lt
  · subst c
    obtain ⟨t,ha,hq⟩ := Maps.exact_parent (k:=k) (@covering) hc hp
    rw [last] at ha hq ⊢
    rw [← hq]
    obtain ⟨le,hi⟩ := BadAt.bound_path bad' ha
    by_cases low : k < K' ∨ k = K' ∧ t < d'
    · have e := copied_link bad' (k:=k)
        (fun _ => (badCoordinates a' bad').root_lt_last) (Nat.le_refl _)
        (fun _ => low) ha 0
      simp only [Context.parentCopy_zero] at e
      exact e
    · have eqk : k = K' := by omega
      have eqt : t = d' := by have := hi eqk; omega
      subst k
      subst t
      obtain ⟨u,v⟩ := force_control bad bad' (@covering) (@inc) last hp hq
      subst K'
      subst r
      have h0 : ((originalMountain a K).row d).parent x = some y := bad.1
      have ep := Option.some.inj (hp.symm.trans h0)
      subst p
      rcases before_parent ha bad'.1 with eq | path
      · exact False.elim (ne ⟨rfl,hq.symm,⟨eq,last, @inc⟩,@covering⟩)
      · exact same_row_seam bad' path
  · have fl : f c < x' := by rw [← last]; exact inc lt (Nat.le_refl _)
    exact Agrees.link (Agrees.flip (original_part bad')) fl (covering hc hp)
end

theorem positive_right {s : Expr} {k i r}
    (ha : ((graph s k).row r).Ancestor i (length s-1)) : ∃ z, Bad s z := by
  cases h : findBadRoot s.values s.legal (length s-1) with
  | some z => exact ⟨z,h⟩
  | none =>
    have e := ofSequence_rootsOne s.values s.legal _ ((findBadRoot_none_iff _ _ _).mp h)
    have le := layers_value_antitone (base s) (Nat.zero_le k) (length s-1)
    change (layers (base s) k).row.value _ ≤ (ofSequence s.values).value (length s-1) at le
    have gt := (layers (base s) k).positive (length s-1)
    have hn := (layers (base s) k).row.parent_none_of_one
      (show (layers (base s) k).row.value (length s-1) = 1 by omega)
    have h0 : (graph s k).height (length s-1) ≤ 0 :=
      ((graph s k).parent_none_iff _ _).mp hn
    have h1 := height_from_ancestor ha
    omega

theorem terminal_choice {s t : Expr} {z : RootAddress} (bad : Bad s z) {f : Nat → Nat}
    (h : DiagramMap (graph s) (graph t) (length s) (length t) f)
    (last : f (length s-1) = length t-1) :
    ∃ z', ∃ he : Bad t z', Aligned (Bad.edge bad) (Bad.edge he) f ∨ Embeds s (expand t 1) := by
  have pos := bad.nonempty
  have hl : length s - 1 + 1 = length s := by omega
  have ma : Maps (originalMountain (base s)) (originalMountain (base t)) f
      (length s-1+1) := by rw [hl]; exact h.maps
  have inc : ∀ {i j}, i < j → j ≤ length s-1 → f i < f j :=
    fun i j => h.inc i (by omega)
  obtain ⟨r,ha,_⟩ := Maps.exact_parent (k:=z.layer) (r:=z.row) (p:=z.column)
    (@ma) (Nat.lt_succ_self _) (Bad.edge bad).1
  rw [last] at ha
  obtain ⟨z',he⟩ := positive_right (s:=t) (k:=z.layer) ha
  refine ⟨z',he,?_⟩
  by_cases align : Aligned (Bad.edge bad) (Bad.edge he) f
  · exact Or.inl align
  apply Or.inr
  have hmaps : Maps (graph s) (Bad.copies he) f (length s-1+1) := no_alignment (Bad.edge bad) (Bad.edge he) (@ma) (@inc) last align
  have limit : ∀ {i}, i < length s → f i < length (expand t 1) := by
    intro i hi
    have l := h.bound hi
    have := he.first
    omega
  rw [hl] at hmaps
  refine ⟨f,limit,h.inc,?_⟩
  intro k r c p hc hp
  exact Agrees.link (Agrees.flip (he.agree 1)) (limit hc) (hmaps hc hp)

theorem aligned_expands {s t : Expr} {z z' : RootAddress} {f : Nat → Nat}
    {bad : Bad s z} {bad' : Bad t z'} (h : Aligned (Bad.edge bad) (Bad.edge bad') f) (n : Nat) :
    Embeds (expand s n) (expand t n) := by
  have a := h.all n
  have es := bad.width n
  have et := bad'.width n
  refine ⟨_,a.restrict (bad.agree n) (bad'.agree n) (Nat.le_of_eq es) ?_⟩
  intro i hi
  exact Nat.lt_of_lt_of_eq (a.bound (Nat.lt_of_lt_of_eq hi es)) et.symm

end OneY.Normalization
