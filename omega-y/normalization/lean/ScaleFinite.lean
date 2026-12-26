import ScaleRepresentation

/-!
Local finiteness of available addresses. The only unbounded family
of free choices at i consists of singletons (i,k).
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

def bare (i k : ℕ) := Addr.tip .sky i k

theorem bare_mono (i : ℕ) : StrictMono (bare i) :=
  fun _ _ e => Addr.tip_right _ _ e

theorem bare_bound (v : h.Valid) (e : h.size ≤ i+1) (p : h ≠ .sky)
    (l : bare i k ≤ h) : k ≤ h.deg := by
  cases h with
  | sky => contradiction
  | tip P j d =>
    rcases Nat.eq_or_lt_of_le (show j ≤ i from Nat.le_of_succ_le_succ e) with rfl|t
    · have z := Addr.base_mono v.1 v.2.1 l
      have q := le_antisymm z (Addr.le_sky P)
      subst P
      exact (bare_mono _).le_iff_le.mp l
    have m : Addr.tip P j d < bare i k := by
      exact Addr.lt_tip v t (Addr.lt_sky (by simp)) _
    exact (m.not_ge l).elim

theorem local_finite (z : Loc A i h) :
    {g | Loc A i g ∧ g ≤ h}.Finite := by
  let U := fun P : Addr => (Addr.tip P i) '' Set.Iio P.deg
  have f : (⋃ P ∈ {g | ∃ r, A g r i}, U P).Finite :=
    (A.finite i).biUnion fun P _ => (Set.finite_Iio P.deg).image _
  have k := (Set.finite_Iic h.deg).image (bare i)
  refine (((A.finite i).union f).union k).subset ?_
  rintro g ⟨s,l⟩
  rcases s.atCol with y|⟨P,d,rfl,b⟩
  · exact .inl (.inl ⟨_,y⟩)
  rcases b with rfl|e
  · exact .inr ⟨d,bare_bound z.valid z.size z.pos l,rfl⟩
  have hp := (Addr.permits_iff (pos e)).mp s.valid.2.2
  exact .inl (.inr (Set.mem_biUnion (show P ∈ {g | ∃ r, A g r i} from ⟨_,e⟩)
    (show _ ∈ U P from ⟨d,hp,rfl⟩)))

theorem Foot.lower (p : A.Foot h i j) (v : Loc A i g) (t : g ≤ h) : A.Foot g i j := by
  rcases p with ⟨rfl,_⟩|e
  · exact .self v
  exact .inr (Table.lower e v t)

theorem Foot.branch (p : A.Foot h i j) (l : k < i) (t : g ≤ h) :
    A g k j ↔ A g k i := by
  rcases p with ⟨rfl,_⟩|e
  · exact Iff.rfl
  exact Table.branch e l t

theorem Foot.same (e : Same A B n) (l : j < n) : A.Foot h i j ↔ B.Foot h i j :=
  or_congr (and_congr_right fun _ => e.loc l) (e l)

theorem Foot.dest_of_root (p : A.Foot h i j) (z : h.q < j) : A h h.q j :=
  p.arrive.source z

theorem Foot.order (p : A.Foot h i j) : Dom (col A j) (col A i) i := by
  rcases p with ⟨rfl,_⟩|e
  · exact Dom.refl _ _
  exact Table.order e

theorem slot_max (s : ∃ h, A h i x) :
    ∃ h, A h i x ∧ ∀ g, A g i x → g ≤ h :=
  max_on (s:={h | A h i x}) ((A.finite x).subset fun _ e => ⟨_,e⟩) s

theorem all_finite (A : Table) : {h | ∃ i j, A h i j}.Finite := by
  have f : (⋃ j ∈ Set.Iio A.n, {h | ∃ i, A h i j}).Finite :=
    (Set.finite_Iio A.n).biUnion fun j _ => A.finite j
  refine f.subset ?_
  rintro h ⟨i,j,e⟩
  exact Set.mem_biUnion (show j ∈ Set.Iio A.n from bound e)
    (show h ∈ {h | ∃ i, A h i j} from ⟨_,e⟩)

end Table

end OmegaY.Normalization.Scale
