import AlignMap

/-!
# Transfer between blocks whose active rows match

Only the layer, component root and lower endpoint of the controlling
edge must match. Physical row numbers, block lengths and lift amounts
may differ. This uses both the classification of copied edges and the
positive transport lemmas for ancestor paths in each of the three
actual graph constructions.
-/
namespace OneY.Normalization
open RootGeometry Numeric RootIndexed CopyCoordinates
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem lifted_link (C : LowerCopy.Context) {r i c : Nat}
    (hy : C.coordinates.y < c) (hx : c ≤ C.coordinates.x)
    (a : (C.mountain.row r).Ancestor i c) (b : Nat) :
    Link C.toRowMountain (C.coordinates.parentCopy b (C.mountain.rootAt r c))
      (C.coordinates.parentCopy b i) (C.coordinates.parentCopy b c) := by
  have ec : C.coordinates.parentCopy b c = C.coordinates.encode c b :=
    C.coordinates.parentCopy_bad b (Nat.le_of_lt hy)
  by_cases lo : r < C.floor
  · refine ⟨r,C.low_ancestor_copy lo a hx b,?_⟩
    rw [ec,C.rootAt_low hy hx lo b]
    exact Nat.le_refl _
  have hr : C.floor ≤ r := Nat.le_of_not_lt lo
  by_cases h : C.InCone c
  · have hi := C.root_le_of_inCone (C.high_ancestor_inCone hr h a)
    have hq := C.root_le_of_inCone (C.high_root_inCone hr h)
    rw [ec,C.coordinates.parentCopy_bad b hi,C.coordinates.parentCopy_bad b hq]
    refine ⟨_,C.lifted_ancestor_copy hr h a hx b,?_⟩
    rw [C.rootAt_lifted hy hx h hr b]
    exact Nat.le_refl _
  · refine ⟨r,C.outside_ancestor_copy hr h a hx b,?_⟩
    rw [ec,C.rootAt_outside hy hx h b]
    exact Nat.le_refl _

theorem copied_link {A : RootedRow} {K d x y : Nat} (bad : BadAt A K d x y)
    {k r i c : Nat} (hy : k < K → y < c)
    (hx : c ≤ x) (last : c = x → k < K ∨ k = K ∧ r < d)
    (a : ((originalMountain A k).row r).Ancestor i c) (b : Nat) :
    Link (expandedMountain A bad k)
      ((badCoordinates A bad).parentCopy b ((originalMountain A k).rootAt r c))
      ((badCoordinates A bad).parentCopy b i) ((badCoordinates A bad).parentCopy b c) := by
  by_cases lo : k < K
  · let C := badAtLowerContext A bad lo
    have e : expandedMountain A bad k = C.toRowMountain := by
      simp only [expandedMountain, lo, ↓reduceDIte, C]
    rw [e]
    exact lifted_link C (hy lo) hx a b
  by_cases eq : k = K
  · subst k
    let C := badAtTerminalContext A bad
    have e : expandedMountain A bad K = C.toRowMountain := by
      simp only [expandedMountain, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rfl
    rw [e]
    change Link C.toRowMountain (C.coordinates.parentCopy b (C.mountain.rootAt r c))
      (C.coordinates.parentCopy b i) (C.coordinates.parentCopy b c)
    by_cases he : c = x
    · have e' : r < C.level := ((last he).resolve_left lo).2
      exact ⟨r,C.low_ancestor_copy e' a hx b,Nat.le_of_eq (C.rootAt_low_parentCopy e' hx b).symm⟩
    · have e' : c < C.coordinates.x := show c < x by omega
      exact ⟨r,C.ancestor_parentCopy a e' b,Nat.le_of_eq (C.rootAt_parentCopy e' b r).symm⟩
  · let C : OrdinaryCopy.Context := ⟨originalMountain A k, badCoordinates A bad⟩
    have e : expandedMountain A bad k = C.toRowMountain := by
      simp only [expandedMountain, lo, ↓reduceDIte, eq, ↓reduceIte]
      rfl
    have e' : c < C.coordinates.x := by
      change c < x
      by_cases h : c = x
      · exact False.elim (eq ((last h).resolve_left lo).1)
      · omega
    rw [e]
    exact ⟨r,C.ancestor_copy a e' b,Nat.le_of_eq (C.rootAt_parentCopy e' b r).symm⟩

/-- A source for each edge, including the two possible readings of a seam. -/
theorem find_source {A : RootedRow} {K d x y : Nat} (h : BadAt A K d x y)
    {k r j : Nat} (hj : x ≤ j) (hr : r < (expandedMountain A h k).height j) :
    ∃ c b u, c ≤ x ∧ (k < K → y < c) ∧ (c = x → k < K ∨ k = K ∧ u < d) ∧
      u < (originalMountain A k).height c ∧
      CopiedFrom (badCoordinates A h) b (rowAtom k (originalMountain A k) u c)
        (rowAtom k (expandedMountain A h k) r j) := by
  let C := badCoordinates A h
  have hlt : C.y < j := Nat.lt_of_lt_of_le C.root_lt_last hj
  obtain ⟨hl,hu⟩ := C.source_bounds j
  generalize cv : C.source j = c at hl hu
  generalize bv : C.block j = b
  have e : C.encode c b = j := by rw [← cv,← bv]; exact C.encode_coordinates hlt
  rw [← e] at hr ⊢
  clear cv bv e
  rcases Nat.eq_or_lt_of_le hu with hc | hc
  · change c = x at hc
    subst c
    by_cases hk : k < K
    · let L := badAtLowerContext A h hk
      have ep : expandedMountain A h k = L.toRowMountain := by
        simp only [expandedMountain,hk,↓reduceDIte,L]
      rw [ep] at hr ⊢
      obtain ⟨u,ht,ht'⟩ := lower_rowAtom_source L k b r x hl (Nat.le_refl _) hr
      exact ⟨x,b,u,Nat.le_refl _,fun _ => hl,fun _ => Or.inl hk,ht,ht'⟩
    by_cases low : k = K ∧ r < d
    · obtain ⟨rfl,lt⟩ := low
      let T := badAtTerminalContext A h
      have ep : expandedMountain A h k = T.toRowMountain := by
        simp only [expandedMountain,Nat.lt_irrefl,↓reduceDIte,↓reduceIte]
        rfl
      rw [ep]
      obtain ⟨hu,hg⟩ := terminal_low_rowAtom_source T k b r lt
      exact ⟨x,b,r,Nat.le_refl _,fun _ => hl,fun _ => Or.inr ⟨rfl,lt⟩,hu,hg⟩
    have ex : C.encode x b = C.encode y (b+1) := (blockCut_succ C b).symm
    rw [ex] at hr ⊢
    obtain ⟨h1,h2⟩ := expanded_root_source A h k (b+1) r (by omega)
      (fun he => Nat.le_of_not_lt fun lt => low ⟨he,lt⟩) hr
    have yx : y < x := C.root_lt_last
    exact ⟨y,b+1,r,Nat.le_of_lt yx,fun e => False.elim (hk e),fun _ => by omega,h1,h2⟩
  · obtain ⟨u,ht,ht'⟩ := expanded_nonroot_source A h k b r c hl hc hr
    change c < x at hc
    exact ⟨c,b,u,Nat.le_of_lt hc,fun _ => hl,fun _ => by omega,ht,ht'⟩

theorem height_from_ancestor {M : RowMountain} {i r c} (h : (M.row r).Ancestor i c) :
    r < M.height c := by
  cases h with
  | direct e | step _ e => exact M.parent_source e

theorem row_below_of_root_lt {M : RowMountain} {r d c : Nat}
    (l : M.rootAt r c < M.rootAt d c) : r < d := by
  apply Nat.lt_of_not_ge
  intro le
  have e := M.rootAt_rootAt le c
  have v := M.rootAt_le d (M.rootAt r c)
  rw [e] at v
  omega

theorem root_lt_of_row_below {M : RowMountain} {d r c}
    (hd : d ≤ M.height c) (lt : r < d) : M.rootAt r c < M.rootAt d c :=
  M.rootAt_strict_mono lt hd

abbrev control (a : RootedRow) (k d x : Nat) :=
  (originalMountain a k).rootAt d x

section Alignment
variable {a a' : RootedRow} {K K' d d' x x' y y' : Nat}
    {h : BadAt a K d x y} {h' : BadAt a' K' d' x' y'} {f : Nat → Nat}

structure Aligned {a a' : RootedRow} {K K' d d' x x' y y' : Nat}
    (h : BadAt a K d x y) (h' : BadAt a' K' d' x' y') (f : Nat → Nat) : Prop where
  layer : K = K'
  row : f (control a K d x) = control a' K' d' x'
  match_ : Matched (badCoordinates a h) (badCoordinates a' h') f
  maps : Maps (originalMountain a) (originalMountain a') f (x+1)

/-- Map an old atom onto an exact row of the right and move that
ancestor path. The deleted column may only be used at a lower row. -/
theorem Aligned.moved (e : Aligned h h' f) {k r c p : Nat}
    (cx : c ≤ x) (cy : k < K → y < c)
    (limit : c = x → k < K ∨ k = K ∧ r < d)
    (hp : ((originalMountain a k).row r).parent c = some p) (b : Nat) :
    Link (expandedMountain a' h' k)
      ((badCoordinates a' h').parentCopy b (f ((originalMountain a k).rootAt r c)))
      ((badCoordinates a' h').parentCopy b (f p))
      ((badCoordinates a' h').parentCopy b (f c)) := by
  obtain ⟨r',hpath,hroot⟩ := Maps.exact_parent (k:=k) (@e.maps) (Nat.lt_succ_of_le cx) hp
  have cut : f y = y' := e.match_.cut
  have last : f x = x' := e.match_.last
  have inc : ∀ {u v : Nat}, u < v → v ≤ x → f u < f v := @e.match_.inc
  rw [← hroot]
  refine copied_link h' ?_ (e.match_.le_last cx) ?_ hpath b
  · intro hk
    rw [← cut]
    exact inc (cy (e.layer.symm ▸ hk)) cx
  · intro eq
    have ce : c = x := by
      rcases Nat.eq_or_lt_of_le cx with u | u
      · exact u
      · have := inc u (Nat.le_refl _)
        omega
    subst c
    rw [last] at hroot
    rcases limit rfl with lt | ⟨eqK,lt⟩
    · exact Or.inl (e.layer ▸ lt)
    · subst k
      have rle : d ≤ (originalMountain a K).height x :=
        Nat.le_of_lt ((originalMountain a K).parent_source h.1)
      have hr := (originalMountain a K).rootAt_strict_mono lt rle
      have hf := inc hr ((originalMountain a K).rootAt_le d x)
      have key : f ((originalMountain a K).rootAt d x) =
          (originalMountain a' K').rootAt d' x' := e.row
      rw [← hroot,key] at hf
      have eq := e.layer
      subst K'
      exact Or.inr ⟨rfl,row_below_of_root_lt hf⟩

theorem original_part {a : RootedRow} {K d x y} (bad : BadAt a K d x y) :
    Agrees (expandedMountain a bad) (originalMountain a) x :=
  fun k r _ hc => expandedMountain_parent_original _ bad k r hc

theorem Aligned.all (e : Aligned h h' f) (n : Nat) :
    DiagramMap (expandedMountain a h) (expandedMountain a' h')
      ((badCoordinates a h).width n) ((badCoordinates a' h').width n)
      (Matched.image (badCoordinates a h) (badCoordinates a' h') f) := by
  let C := badCoordinates a h
  let D := badCoordinates a' h'
  let g := Matched.image C D f
  have ma : Matched C D f := e.match_
  refine ⟨fun hi => ma.bound hi,fun hi _ => ma.strict hi,?_⟩
  intro k r j p _ hp
  change Link (expandedMountain a' h' k)
    (g ((expandedMountain a h k).rootAt r j)) (g p) (g j)
  by_cases lt : j < x
  · have oj := (original_part h).root (k:=k) (r:=r) lt
    have pl : p < j := (expandedMountain a h k).row r |>.parent_left hp
    have ql := (originalMountain a k).rootAt_le r j
    have go : ∀ {i}, i ≤ x → g i = f i := fun hi => ma.original hi
    rw [oj,go (by omega),go (by omega),go (by omega)]
    have fx : f j < x' := by
      rw [← show f x = x' from ma.last]
      exact ma.inc lt (Nat.le_refl _)
    exact Agrees.link (Agrees.flip (original_part h')) fx
      (e.maps (by omega) (((original_part h) k r j lt).symm.trans hp))
  obtain ⟨c,b,u,hcx,hcy,hl,hu,hs⟩ := find_source h (Nat.le_of_not_gt lt)
    ((expandedMountain a h k).parent_source hp)
  obtain ⟨w,hw⟩ := (originalMountain a k).parent_exists _ _ hu
  have wp := ((originalMountain a k).row u).parent_left hw
  have rp := (originalMountain a k).rootAt_le u c
  have ql : (expandedMountain a h k).rootAt r j ≤ C.parentCopy b ((originalMountain a k).rootAt u c) := by
    rcases hs.2.2.2 with he | ⟨he,he'⟩
    · exact Nat.le_of_eq he
    · change (expandedMountain a h k).rootAt r j < C.y+b*C.length at he
      change C.y ≤ (originalMountain a k).rootAt u c at he'
      rw [C.parentCopy_bad b he']
      omega
  have eqp : p = C.parentCopy b w := by
    have t := hs.2.1
    simp only [rowAtom,hp,hw,Option.getD_some] at t
    exact t
  have eqj : j = C.parentCopy b c := hs.2.2.1
  apply Link.mono (q:=g (C.parentCopy b ((originalMountain a k).rootAt u c)))
  · have go : ∀ {i}, i ≤ x → g (C.parentCopy b i) = D.parentCopy b (f i) :=
      fun hi => ma.move hi b
    rw [eqp,eqj,go (by omega),go (by omega),go hcx]
    exact e.moved hcx hcy hl hw b
  · rcases Nat.eq_or_lt_of_le ql with eq | lt
    · exact Nat.le_of_eq (congrArg g eq.symm).symm
    · exact Nat.le_of_lt (ma.strict lt)
end Alignment
end OneY.Normalization
