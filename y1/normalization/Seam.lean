import Arc

/-! # The exact first seam, including the cut at the active row -/
namespace OneY.Normalization
open RootGeometry Numeric RootIndexed CopyCoordinates
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1400000

abbrev Below (k r K d : Nat) : Prop := k < K ∨ k = K ∧ r < d

theorem active_before {a : RootedRow} {K d x y k r} (h : BadAt a K d x y)
    (low : Below k r K d)
    (conf : r ≤ (originalMountain a k).height y) :
    ((originalMountain a k).row r).Ancestor y x := by
  rcases low with e | ⟨rfl,e⟩
  · obtain ⟨ht,hr⟩ := active_parent_lower_root a h.1 e
    let M := originalMountain a k
    change M.height y < M.height x at ht
    change M.rootAt (M.height y) x = y at hr
    rcases (M.rootAt_eq_iff_path rfl).mp hr with p|p
    · exact ParentForest.Refines.ancestor (M.refines_le conf) p
    · subst y; omega
  · exact ParentForest.Refines.ancestor ((originalMountain a k).refines_le (Nat.le_of_lt e))
      (.direct h.1)

theorem high_seam {a : RootedRow} {K d x y k r} (h : BadAt a K d x y)
    (high : ¬ Below k r K d) (b : Nat) :
    ((expandedMountain a h k).row r).parent ((badCoordinates a h).encode x b) =
      ((originalMountain a k).row r).parent y := by
  have nk : ¬ k < K := fun lt => high (.inl lt)
  by_cases eq : k = K
  · subst k
    let T := badAtTerminalContext a h
    have hm : expandedMountain a h K = T.toRowMountain := by
      simp only [expandedMountain, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rfl
    rw [hm]
    have le : T.level ≤ r := Nat.le_of_not_lt (fun lt => high (.inr ⟨rfl,lt⟩))
    exact (T.parent_encode T.coordinates.root_lt_last (Nat.le_refl _) b r).trans
      (if_pos ⟨rfl,le⟩)
  · let C : OrdinaryCopy.Context := ⟨originalMountain a k, badCoordinates a h⟩
    have hm : expandedMountain a h k = C.toRowMountain := by
      simp only [expandedMountain,nk,↓reduceDIte,eq,↓reduceIte]
      rfl
    have ex : C.coordinates.encode x b = C.coordinates.encode C.coordinates.y (b+1) :=
      (blockCut_succ C.coordinates b).symm
    rw [hm]
    change C.parent r (C.coordinates.encode x b) = (C.mountain.row r).parent C.coordinates.y
    rw [ex,C.parent_encode (Nat.le_refl _) C.coordinates.root_lt_last]
    cases hp : (C.mountain.row r).parent C.coordinates.y with
    | none => rfl
    | some p =>
      rw [Option.map_some,C.coordinates.parentCopy_good _ ((C.mountain.row r).parent_left hp)]

theorem low_seam {a : RootedRow} {K d x y k r} (h : BadAt a K d x y)
    (low : Below k r K d) :
    ((expandedMountain a h k).row r).parent x = ((originalMountain a k).row r).parent x := by
  rcases low with e | ⟨rfl,e⟩
  · let L := badAtLowerContext a h e
    have hm : expandedMountain a h k = L.toRowMountain := by
      simp only [expandedMountain,e,↓reduceDIte,L]
    rw [hm]
    exact L.parent_original (Nat.le_refl _)
  · let T := badAtTerminalContext a h
    have hm : expandedMountain a h k = T.toRowMountain := by
      simp only [expandedMountain,Nat.lt_irrefl,↓reduceDIte,↓reduceIte]
      rfl
    rw [hm]
    exact T.parent_low_original e (Nat.le_refl _)

theorem row_transfer {F G : ParentForest} {x y i}
    (e : F.parent x = G.parent y)
    (h : ∀ j, j < x → j < y → F.parent j = G.parent j) (p : F.Ancestor i x) :
    G.Ancestor i y ∧ G.root y = F.root x := by
  obtain ⟨z,hz⟩ : ∃ z, F.parent x = some z := by
    cases p with
    | direct b | step _ b => exact ⟨_,b⟩
  have hz' := e.symm.trans hz
  have a := F.parent_left hz
  have b := G.parent_left hz'
  have l : z < min x y := by omega
  have g : ∀ j, j < min x y → F.parent j = G.parent j := fun j hj => h j (by omega) (by omega)
  constructor
  · rcases before_parent p hz with rfl | hi
    · exact .direct hz'
    · exact .step (ParentForest.ancestor_prefix_forward _ _ _ g hi l) hz'
  · rw [G.root_of_parent_some hz',F.root_of_parent_some hz]
    exact (ParentForest.root_prefix_congr _ _ _ g _ l).symm

variable {a : RootedRow} {K d x y k r q i : Nat}

theorem old_path (h : BadAt a K d x y) (low : Below k r K d) :
    (((expandedMountain a h k).row r).Ancestor i x ∧ (expandedMountain a h k).rootAt r x = q) ↔
    (((originalMountain a k).row r).Ancestor i x ∧ (originalMountain a k).rootAt r x = q) := by
  have e := low_seam h low
  constructor
  · rintro ⟨p,z⟩
    have t := row_transfer e (fun _ hj _ => expandedMountain_parent_original a h k r hj) p
    exact ⟨t.1,t.2.trans z⟩
  · rintro ⟨p,z⟩
    have t := row_transfer e.symm (fun _ hj _ => (expandedMountain_parent_original a h k r hj).symm) p
    exact ⟨t.1,t.2.trans z⟩

theorem root_path (h : BadAt a K d x y) (high : ¬ Below k r K d) :
    (((expandedMountain a h k).row r).Ancestor i x ∧ (expandedMountain a h k).rootAt r x = q) ↔
    (((originalMountain a k).row r).Ancestor i y ∧ (originalMountain a k).rootAt r y = q) := by
  have e := high_seam h high 0
  rw [Context.encode,Nat.zero_mul,Nat.add_zero] at e
  constructor
  · rintro ⟨p,z⟩
    have t := row_transfer e (fun _ hj _ => expandedMountain_parent_original a h k r hj) p
    exact ⟨t.1,t.2.trans z⟩
  · rintro ⟨p,z⟩
    have t := row_transfer e.symm (fun _ _ hj => (expandedMountain_parent_original a h k r hj).symm) p
    exact ⟨t.1,t.2.trans z⟩

theorem seam_left (h : BadAt a K d x y) (hi : i < y) :
    Arc (expandedMountain a h k) q i x ↔ Arc (originalMountain a k) q i y := by
  constructor
  · rintro ⟨r,p,e⟩
    by_cases low : Below k r K d
    · obtain ⟨b,eq⟩ := (old_path h low).mp ⟨p,e⟩
      have hy : r ≤ (originalMountain a k).height y := by
        rcases low with l | ⟨rfl,l⟩
        · obtain ⟨ht,hr⟩ := active_parent_lower_root a h.1 l
          let M := originalMountain a k
          change M.height y < M.height x at ht
          change M.rootAt (M.height y) x = y at hr
          have le : M.rootAt r x ≤ i :=
            Nat.le_trans (Nat.le_of_eq (ParentForest.root_eq_of_ancestor b)) (M.rootAt_le r i)
          exact Nat.le_of_lt (row_below_of_root_lt
            (show M.rootAt r x < M.rootAt (M.height y) x by rw [hr]; omega))
        · have hx := (originalMountain a k).parent_endpoint (r:=d) (c:=x) (p:=y) h.1
          omega
      have c := active_before h low hy
      exact ⟨r,common_ancestor b c hi,(ParentForest.root_eq_of_ancestor c).symm.trans eq⟩
    · exact ⟨r,(root_path h low).mp ⟨p,e⟩⟩
  · rintro ⟨r,p,e⟩
    by_cases low : Below k r K d
    · have c := active_before h low (Nat.le_of_lt (height_from_ancestor p))
      exact ⟨r,(old_path h low).mpr ⟨p.trans c,(ParentForest.root_eq_of_ancestor c).trans e⟩⟩
    · exact ⟨r,(root_path h low).mpr ⟨p,e⟩⟩

/-- The exact column after one decrement. In the right part, precisely
the top controlling bit at the active parent is removed. -/
theorem seam_right (h : BadAt a K d x y) (hi : y ≤ i) :
    Arc (expandedMountain a h k) q i x ↔
      Arc (originalMountain a k) q i x ∧ ¬(i = y ∧ k = K ∧ q = control a K d x) := by
  constructor
  · rintro ⟨r,p,e⟩
    by_cases low : Below k r K d
    · obtain ⟨b,eq⟩ := (old_path h low).mp ⟨p,e⟩
      refine ⟨⟨r,b,eq⟩,?_⟩
      rintro ⟨rfl,rfl,rfl⟩
      have lt := (low.resolve_left (Nat.lt_irrefl _)).2
      have aeq := (originalMountain a k).rootAt_strict_mono lt
        (Nat.le_of_lt ((originalMountain a k).parent_source (c:=x) (p:=i) (r:=d) h.1))
      exact (Nat.ne_of_lt aeq) eq
    · have hx := ((root_path h low).mp ⟨p,e⟩).1.lt; omega
  · rintro ⟨⟨r,b,eq⟩,ne⟩
    obtain ⟨l,up⟩ := BadAt.bound_path h b
    have lo : Below k r K d := by
      by_cases e : k = K
      · subst k
        have le := up rfl
        rcases Nat.eq_or_lt_of_le le with rfl | lt
        · rcases before_parent b h.1 with g | g
          · exact False.elim (ne ⟨g,rfl,eq.symm⟩)
          · have := g.lt; omega
        · exact .inr ⟨rfl,lt⟩
      · exact .inl (by omega)
    exact ⟨r,(old_path h lo).mpr ⟨b,eq⟩⟩

end OneY.Normalization

#print axioms OneY.Normalization.seam_left
#print axioms OneY.Normalization.seam_right
