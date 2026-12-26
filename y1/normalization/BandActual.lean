import Band
import Seam

/-! # The actual lifted expansion is a block insertion in arc coordinates -/
namespace OneY.Normalization
open RootGeometry Numeric RootIndexed CopyCoordinates
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {a : RootedRow} {K d x y k r b p q i j : Nat}

theorem band_lift (h : BadAt a K d x y) (lo : y < j) (hi : j ≤ x)
    (arc : Arc (expandedMountain a h k) q i j) (b : Nat) :
    Link (expandedMountain a h k) (push y (b*(x-y)) q)
      (push y (b*(x-y)) i) (push y (b*(x-y)) j) := by
  let C := badCoordinates a h
  change Link _ (C.parentCopy b q) (C.parentCopy b i) (C.parentCopy b j)
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · obtain ⟨r,g,e⟩ := arc
    by_cases low : Below k r K d
    · obtain ⟨g',e'⟩ := (old_path h low).mp ⟨g,e⟩
      rw [← e']
      exact copied_link h (fun _ => lo) (Nat.le_refl _) (fun _ => low) g' b
    · obtain ⟨g',e'⟩ := (root_path h low).mp ⟨g,e⟩
      have iq : q ≤ i := (show Arc (originalMountain a k) q i y from ⟨r,g',e'⟩).le
      have iy := g'.lt
      have qy : q < C.y := Nat.lt_of_le_of_lt iq iy
      have ha := copied_link h (k:=k) (i:=i)
        (fun l => False.elim (low (.inl l))) (Nat.le_of_lt lo)
        (fun e => False.elim ((Nat.ne_of_lt lo) e)) g' (b+1)
      have ex : C.parentCopy b j = C.parentCopy (b+1) y := by
        change C.parentCopy b C.x = C.parentCopy (b+1) C.y
        rw [C.parentCopy_bad _ (Nat.le_of_lt C.root_lt_last),
            C.parentCopy_bad _ (Nat.le_refl _)]
        exact (blockCut_succ C b).symm
      change Link _ (C.parentCopy (b+1) _) (C.parentCopy (b+1) i) (C.parentCopy (b+1) y) at ha
      rw [e', C.parentCopy_good _ qy,C.parentCopy_good _ (show i < C.y from iy)] at ha
      rw [ex,C.parentCopy_good _ qy,C.parentCopy_good _ (show i < C.y from iy)]
      exact ha
  · obtain ⟨r,p,rfl⟩ := (original_part h).arc lt arc
    exact copied_link h (fun _ => lo) (Nat.le_of_lt lt) (fun _ => by omega) p b

theorem band_atom (h : BadAt a K d x y) (lo : y < j) (hi : j ≤ x)
    (seam : j = x → Below k r K d)
    (hp : r < (expandedMountain a h k).height ((badCoordinates a h).encode j b)) :
    ∃ u, (j = x → Below k u K d) ∧ u < (originalMountain a k).height j ∧
      CopiedFrom (badCoordinates a h) b (rowAtom k (originalMountain a k) u j)
        (rowAtom k (expandedMountain a h k) r ((badCoordinates a h).encode j b)) := by
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · rcases seam rfl with low | ⟨rfl,low⟩
    · let L := badAtLowerContext a h low
      have hm : expandedMountain a h k = L.toRowMountain := by
        simp only [expandedMountain, low, ↓reduceDIte, L]
      rw [hm] at hp ⊢
      obtain ⟨u,l,t⟩ := lower_rowAtom_source L k b r j lo (Nat.le_refl _) hp
      exact ⟨u,fun _ => .inl low,l,t⟩
    · let T := badAtTerminalContext a h
      have hm : expandedMountain a h k = T.toRowMountain := by
        simp only [expandedMountain, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rfl
      rw [hm]
      obtain ⟨l,t⟩ := terminal_low_rowAtom_source T k b r low
      exact ⟨r,seam,l,t⟩
  · obtain ⟨u,l,e⟩ := expanded_nonroot_source a h k b r j lo lt hp
    exact ⟨u,fun _ => by omega,l,e⟩

theorem band_source (h : BadAt a K d x y) (b : Nat) (lo : y < j) (hi : j ≤ x)
    (hp : ((expandedMountain a h k).row r).parent (push y (b*(x-y)) j) = some p) :
    ∃ v, p = push y (b*(x-y)) v ∧ Link (expandedMountain a h k)
      (pull y (b*(x-y)) ((expandedMountain a h k).rootAt r (push y (b*(x-y)) j))) v j := by
  let C := badCoordinates a h
  let M := expandedMountain a h k
  rw [push_right _ (Nat.le_of_lt lo)] at hp ⊢
  change (M.row r).parent (C.encode j b) = some p at hp
  change ∃ v, p = C.parentCopy b v ∧ Link M (pull y (b*C.length) (M.rootAt r (C.encode j b))) v j
  by_cases seam : j = x → Below k r K d
  · obtain ⟨u,lt,ht,src⟩ := band_atom h (b:=b) lo hi seam (M.parent_source hp)
    obtain ⟨v,hv⟩ := (originalMountain a k).parent_exists _ _ ht
    have ps : p = C.parentCopy b v := by
      have t := src.2.1
      change ((M.row r).parent (C.encode j b)).getD (C.encode j b) = C.parentCopy b
        ((((originalMountain a k).row u).parent j).getD j) at t
      rw [hp,hv] at t
      exact t
    have root : M.rootAt r (C.encode j b) ≤ C.parentCopy b ((originalMountain a k).rootAt u j) := by
      rcases src.2.2.2 with e | ⟨e,g⟩
      · exact Nat.le_of_eq e
      · change M.rootAt r (C.encode j b) < C.y+b*C.length at e
        change C.y ≤ (originalMountain a k).rootAt u j at g
        rw [C.parentCopy_bad b g]; omega
    have a' : Arc M ((originalMountain a k).rootAt u j) v j := by
      rcases Nat.eq_or_lt_of_le hi with rfl|l
      · exact ⟨u,(old_path h (lt rfl)).mpr ⟨.direct hv,rfl⟩⟩
      · exact (original_part h).flip.arc l ⟨u,.direct hv,rfl⟩
    exact ⟨v,ps,a'.link.mono (pull_le_iff.mpr root)⟩
  · have e : j = x := by rcases Nat.eq_or_lt_of_le hi with e|e; exact e; exact False.elim (seam (fun _ => by omega))
    subst j
    have high : ¬ Below k r K d := fun lt => seam (fun _ => lt)
    have he : ((originalMountain a k).row r).parent y = some p := (high_seam h high b).symm.trans hp
    have hy := ((originalMountain a k).row r).parent_left he
    have hx : (M.row r).parent x = some p := by
      have b0 := (high_seam h high 0).trans he
      simpa only [Context.encode,Nat.zero_mul,Nat.add_zero] using b0
    refine ⟨p,(C.parentCopy_good b hy).symm,r,.direct hx,?_⟩
    rw [M.rootAt_of_parent hp,M.rootAt_of_parent hx]
    rw [pull_left _ (Nat.le_trans (M.rootAt_le _ _) (Nat.le_of_lt hy))]
    exact Nat.le_refl _

/-- At any layer and for any copy index the new block is precisely
the slide of the first block, where the first seam has already been
lowered. In particular this describes later seams as well. -/
theorem actual_band (h : BadAt a K d x y) (k b : Nat) :
    Band (expandedMountain a h k) (expandedMountain a h k) y (b*(x-y)) x := by
  induction b with
  | zero =>
    refine ⟨fun _ => Iff.rfl,?_,fun p t g => band_lift h p t g 0,fun l t g => band_source h 0 l t g⟩
    intro q i _
    rw [Nat.zero_mul,Nat.add_zero]
  | succ b ih =>
    refine ⟨fun _ => Iff.rfl,?_,fun p t g => band_lift h p t g (b+1),fun l t g => band_source h (b+1) l t g⟩
    intro q i l
    by_cases g : q ≤ i
    · have ex : y+(b+1)*(x-y) = push y (b*(x-y)) x := by
        have he : y < x := (badCoordinates a h).root_lt_last
        rw [push_right _ (Nat.le_of_lt he),Nat.succ_mul]
        omega
      have e := ih.image (q:=q) (i:=i) (Nat.le_refl x)
      rw [push_left _ l,push_left _ (Nat.lt_of_le_of_lt g l)] at e
      rw [ex,e,seam_left h l]
      exact (original_part h).flip.arc_iff (show y < x from (badCoordinates a h).root_lt_last)
    · exact iff_of_false (fun t => g t.le) (fun t => g t.le)

end OneY.Normalization

#print axioms OneY.Normalization.actual_band
