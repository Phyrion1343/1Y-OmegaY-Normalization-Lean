import Rank

/-!
# A finite test for equality of two expansion tails, I

The graph of each layer is determined by two complete consecutive blocks.
This includes lower layers whose columns may gain arbitrarily many rows.
All coordinates in this file are actual physical rows and columns.
-/
namespace OneY.Normalization
open OneY.Numeric OneY.RootGeometry
set_option autoImplicit false

/-- The row of the preceding block corresponding to a new parent. -/
def oldRow (f d r : Nat) : Nat := if r < f then r else max f (r-d)

/-- Parents to the left of the preceding block are fixed. -/
def move (y L p : Nat) : Nat := if p < y then p else p+L

/-- The block beginning at y is followed by copies at distance L.
The seam on the right belongs to the same block as its interior. -/
def Period (M : RowMountain) (y L : Nat) : Prop :=
  ∀ s, y < s → s ≤ y+L → ∃ d, ∀ b : Nat,
    M.height (s+(b+1)*L) = M.height (s+b*L) + d ∧
    ∀ r, (M.row r).parent (s+(b+1)*L) =
      ((M.row (oldRow (M.height (y+b*L)) d r)).parent (s+b*L)).map (move (y+b*L) L)

private theorem row_zero (f r : Nat) : oldRow f 0 r = r := by
  unfold oldRow
  split <;> omega

private theorem moving (C : CopyCoordinates.Context) (b : Nat) (p : Option Nat) :
    p.map (C.parentCopy (b+1)) =
      (p.map (C.parentCopy b)).map (move (C.y+b*C.length) C.length) := by
  cases p with
  | none => rfl
  | some q =>
    simp only [Option.map_some, CopyCoordinates.Context.parentCopy, move, Nat.add_mul, Nat.one_mul]
    split_ifs <;> congr 1 <;> omega

private theorem fixed (M : RowMountain) (y b L r : Nat) :
    (M.row r).parent y = ((M.row r).parent y).map (move (y+b*L) L) := by
  cases h : (M.row r).parent y with
  | none => rfl
  | some q =>
    have hp := (M.row r).parent_left h
    rw [Option.map_some, move, if_pos (by omega : q < y+b*L)]

theorem terminal_period (C : TerminalCopy.Context) :
    Period C.toRowMountain C.coordinates.y C.coordinates.length := by
  intro s hs hx
  rw [C.coordinates.root_add_length] at hx
  refine ⟨0, fun b => ⟨?_, ?_⟩⟩
  · change C.height (C.coordinates.encode s (b+1)) = C.height (C.coordinates.encode s b)+0
    rw [C.height_encode hs hx, C.height_encode hs hx, Nat.add_zero]
  · intro r
    rw [row_zero]
    change C.parent r (C.coordinates.encode s (b+1)) =
      (C.parent r (C.coordinates.encode s b)).map _
    rw [C.parent_encode hs hx, C.parent_encode hs hx]
    split
    · exact fixed _ _ _ _ _
    · exact moving _ _ _

private theorem ordinary_at_seam (C : OrdinaryCopy.Context) (b : Nat) :
    C.coordinates.x + b*C.coordinates.length =
      C.coordinates.parentCopy (b+1) C.coordinates.y := by
  rw [C.coordinates.parentCopy_bad _ (Nat.le_refl _), Nat.add_mul, Nat.one_mul]
  have := C.coordinates.root_add_length
  omega

private theorem ordinary_parent (C : OrdinaryCopy.Context) (b r : Nat) :
    C.parent r (C.coordinates.x + b*C.coordinates.length) =
    (C.mountain.row r).parent C.coordinates.y := by
  rw [ordinary_at_seam, C.parent_parentCopy C.coordinates.root_lt_last]
  cases h : (C.mountain.row r).parent C.coordinates.y with
  | none => rfl
  | some q =>
    rw [Option.map_some, C.coordinates.parentCopy_good _ ((C.mountain.row r).parent_left h)]

theorem ordinary_period (C : OrdinaryCopy.Context) :
    Period C.toRowMountain C.coordinates.y C.coordinates.length := by
  intro s hs hx
  rw [C.coordinates.root_add_length] at hx
  refine ⟨0, fun b => ⟨?_, ?_⟩⟩
  · change C.height (s+(b+1)*C.coordinates.length) = C.height (s+b*C.coordinates.length)+0
    by_cases e : s = C.coordinates.x
    · subst s
      rw [ordinary_at_seam, ordinary_at_seam C b, C.height_parentCopy C.coordinates.root_lt_last,
        C.height_parentCopy C.coordinates.root_lt_last, Nat.add_zero]
    · have hs' : s < C.coordinates.x := by omega
      rw [← C.coordinates.parentCopy_bad _ hs.le, ← C.coordinates.parentCopy_bad b hs.le,
        C.height_parentCopy hs', C.height_parentCopy hs', Nat.add_zero]
  · intro r
    rw [row_zero]
    change C.parent r (s+(b+1)*C.coordinates.length) =
      (C.parent r (s+b*C.coordinates.length)).map _
    by_cases e : s = C.coordinates.x
    · subst s
      rw [ordinary_parent, ordinary_parent]
      exact fixed _ _ _ _ _
    · have hs' : s < C.coordinates.x := by omega
      rw [← C.coordinates.parentCopy_bad _ hs.le, ← C.coordinates.parentCopy_bad b hs.le,
        C.parent_parentCopy hs', C.parent_parentCopy hs']
      exact moving _ _ _

private theorem cone_parent (C : LowerCopy.Context) {s : Nat}
    (hs : C.coordinates.y < s) (hx : s ≤ C.coordinates.x)
    (hc : C.InCone s) (b r : Nat) :
    C.parent r (C.coordinates.encode s b) =
      ((C.mountain.row (oldRow C.floor (b*C.rise) r)).parent s).map
        (C.coordinates.parentCopy b) := by
  by_cases h : r < C.floor
  · rw [oldRow, if_pos h, C.parent_encode_low hs hx h]
  have hr : C.floor ≤ r := by omega
  have he : C.floor ≤ oldRow C.floor (b*C.rise) r := by
    rw [oldRow, if_neg h]; omega
  have e : C.parent r (C.coordinates.encode s b) =
      ((C.mountain.row (oldRow C.floor (b*C.rise) r)).parent s).map
        (fun p => p+b*C.coordinates.length) := by
    rw [C.parent_encode hs hx, if_pos ⟨hc,hr⟩, oldRow, if_neg h]
    split
    · rw [max_eq_left (by omega)]
    · rw [max_eq_right (by omega)]
  rw [e]
  cases hp : (C.mountain.row (oldRow C.floor (b*C.rise) r)).parent s with
  | none => rfl
  | some q =>
    have hy := C.root_le_of_inCone (C.high_parent_inCone hc he hp)
    rw [Option.map_some, Option.map_some, C.coordinates.parentCopy_bad b hy]

private theorem row_comp (f d e r : Nat) :
    oldRow f (d+e) r = oldRow f d (oldRow (f+d) e r) := by
  unfold oldRow
  split_ifs <;> omega

theorem lower_period (C : LowerCopy.Context) :
    Period C.toRowMountain C.coordinates.y C.coordinates.length := by
  intro s hs hx
  rw [C.coordinates.root_add_length] at hx
  by_cases hc : C.InCone s
  · refine ⟨C.rise, fun b => ⟨?_, ?_⟩⟩
    · change C.height (C.coordinates.encode s (b+1)) =
        C.height (C.coordinates.encode s b) + C.rise
      rw [C.height_encode hs hx, C.height_encode hs hx, if_pos hc, if_pos hc,
        Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · intro r
      change C.parent r (C.coordinates.encode s (b+1)) =
        (C.parent (oldRow (C.height (C.coordinates.y+b*C.coordinates.length)) C.rise r)
          (C.coordinates.encode s b)).map _
      rw [C.height_root_copy, cone_parent C hs hx hc, cone_parent C hs hx hc,
        Nat.add_mul, Nat.one_mul, row_comp]
      exact moving _ _ _
  · refine ⟨0, fun b => ⟨?_, ?_⟩⟩
    · change C.height (C.coordinates.encode s (b+1)) = C.height (C.coordinates.encode s b)+0
      rw [C.height_encode hs hx, C.height_encode hs hx, if_neg hc, if_neg hc, Nat.add_zero]
    · intro r
      rw [row_zero]
      change C.parent r (C.coordinates.encode s (b+1)) =
        (C.parent r (C.coordinates.encode s b)).map _
      rw [C.parent_encode hs hx, C.parent_encode hs hx,
        if_neg (by intro h; exact hc h.1), if_neg (by intro h; exact hc h.1)]
      exact moving _ _ _

theorem expanded_period (a : RootedRow) {K d x y : Nat}
    (h : BadAt a K d x y) (k : Nat) : Period (expandedMountain a h k) y (x-y) := by
  rcases Nat.lt_trichotomy k K with hl | he | hg
  · rw [expandedMountain, dif_pos hl]
    exact lower_period (badAtLowerContext a h hl)
  · subst k
    rw [expandedMountain_active]
    exact terminal_period (badAtTerminalContext a h)
  · rw [expandedMountain_above a h hg]
    exact ordinary_period _

variable {M N : RowMountain} {y L : Nat}

theorem Period.shift (h : Period M y L) (a : Nat) : Period M (y+a*L) L := by
  intro s hs hx
  obtain ⟨d,rule⟩ := h (s-a*L) (by omega) (by omega)
  refine ⟨d, fun b => ?_⟩
  have h' := rule (a+b)
  rw [show s-a*L+(a+b+1)*L = s+(b+1)*L by
        rw [Nat.add_assoc, Nat.add_mul a]; omega,
      show s-a*L+(a+b)*L = s+b*L by rw [Nat.add_mul]; omega,
      show y+(a+b)*L = y+a*L+b*L by rw [Nat.add_mul]; omega] at h'
  exact h'

def SameColumn (M N : RowMountain) (c : Nat) : Prop :=
  M.height c = N.height c ∧ ∀ r, (M.row r).parent c = (N.row r).parent c

/-- Matching columns up to but excluding the third right seam suffice. -/
theorem Period.extends_eq (hM : Period M y L) (hN : Period N y L) (pos : 0 < L)
    (pre : ∀ c, c < y+3*L → SameColumn M N c) (c : Nat) : SameColumn M N c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases h : c < y+3*L
    · exact pre c h
    let C : CopyCoordinates.Context := ⟨y, y+L, by omega⟩
    let s := C.source (c-L)
    let b := C.block (c-L)
    have len : C.length = L := by simp [C, CopyCoordinates.Context.length]
    have hs : y < s ∧ s ≤ y+L := C.source_bounds _
    have hc : s+(b+1)*L = c := by
      have e : s+b*C.length = c-L := C.encode_coordinates
        (show C.y < c-L from show y < c-L by omega)
      rw [len] at e
      rw [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨d,m⟩ := hM _ hs.1 hs.2
    obtain ⟨e,n⟩ := hN _ hs.1 hs.2
    have de : d = e := by
      have m0 := (m 0).1
      have n0 := (n 0).1
      simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at m0 n0
      rw [(pre _ (by omega : s+L < y+3*L)).1, (pre _ (by omega : s < y+3*L)).1] at m0
      exact Nat.add_left_cancel (m0.symm.trans n0)
    subst e
    have back : s+b*L < c := by rw [Nat.add_mul, Nat.one_mul] at hc; omega
    have col := ih _ back
    have start := ih (y+b*L) (by omega)
    rw [← hc]
    constructor
    · rw [(m b).1, (n b).1, col.1]
    · intro r
      rw [(m b).2, (n b).2, start.1, col.2]

end OneY.Normalization
