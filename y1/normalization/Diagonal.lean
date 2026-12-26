import Control

/-!
# Every finite lifted tower maps into a diagonal generated word

The diagonal is built directly by a single expansion of a two-column
seed whose active layer is above all layers used on the left.
-/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem initial_parent (a : RootedRow) : a.row.forest.parent 0 = none := by
  cases h : a.row.forest.parent 0 with
  | none => rfl
  | some p => have := a.row.forest.parent_left h; omega

theorem second_parent (a : RootedRow) (h : 1 < a.row.value 1) :
    a.row.forest.parent 1 = some 0 := by
  cases hp : a.row.forest.parent 1 with
  | none => have := a.rootsOne _ hp; omega
  | some p =>
    have l := a.row.forest.parent_left hp
    rw [show p = 0 by omega]

theorem second_next (a : RootedRow) (h : 1 < a.row.value 1) :
    a.extract.row.value 1 + 1 = a.row.value 1 := by
  let M := mountain a.row a.positive
  have v0 := a.rootsOne _ (initial_parent a)
  have p1 := second_parent a h
  have h0 : M.height 0 ≤ 0 := (M.parent_none_iff 0 0).mp (initial_parent a)
  have h1 : 0 < M.height 1 := M.parent_source (r:=0) p1
  have ht : height a.row 1 = 1 := by
    change M.height 1 = 1
    by_cases g : 1 < M.height 1
    · obtain ⟨p,hp⟩ := M.parent_exists 1 1 g
      have := (M.row 1).parent_left hp
      have e := M.parent_endpoint hp
      rw [show p = 0 by omega] at e
      omega
    · omega
  change topValue a.row 1 + 1 = a.row.value 1
  rw [topValue,ht]
  change a.row.difference 1 + 1 = a.row.value 1
  simp only [Row.difference,p1,v0]
  omega

theorem diagonal_layer (m : Nat) {k} (hk : k ≤ m) :
    (layers (base (Expr.seed (m+1))) k).row.value 1 + k = m+2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := ih (by omega)
    have tail := second_next (layers (base (Expr.seed (m+1))) k) (by omega)
    change (layers (base (Expr.seed (m+1))) k).extract.row.value 1 + (k+1) = m+2
    omega

theorem diagonal_root (m : Nat) :
    ∃ z, Bad (Expr.seed (m+1)) z ∧ m ≤ z.layer ∧ z.column = 0 := by
  let s := Expr.seed (m+1)
  have hm := diagonal_layer m (Nat.le_refl _)
  have hp : ((graph s m).row 0).parent 1 = some 0 :=
    second_parent (layers (base (Expr.seed (m+1))) m) (by omega)
  obtain ⟨z,h⟩ := positive_right (s:=s) (k:=m) (r:=0) (i:=0) (.direct hp)
  have hz : z.column < 1 := h.left
  have e := h.upper (k:=m) (r:=0) hp
  exact ⟨z,h,e.1,by omega⟩

theorem cone_diagonal (C : LowerCopy.Context) (hy : C.coordinates.y = 0)
    (hx : C.coordinates.x = 1) (i : Nat) :
    Link C.toRowMountain i i (i+1) := by
  have e := C.last_root
  have a : (C.mountain.row C.floor).Ancestor C.coordinates.y C.coordinates.x := by
    rcases (C.mountain.rootAt_eq_iff_path (q:=C.coordinates.y)
      (c:=C.coordinates.x) (r:=C.floor) rfl).mp e with g | g
    · exact g
    · omega
  have up := lifted_link C C.coordinates.root_lt_last (Nat.le_refl _) a i
  have hh : C.mountain.rootAt C.floor C.coordinates.x = C.coordinates.y := e
  rw [hh,C.coordinates.parentCopy_bad _ (Nat.le_refl _),
      C.coordinates.parentCopy_bad _ (Nat.le_of_lt C.coordinates.root_lt_last)] at up
  have le : C.coordinates.length = 1 := by
    rw [CopyCoordinates.Context.length,hx,hy]
  rw [le,hx,hy,Nat.mul_one,Nat.zero_add,Nat.add_comm] at up
  exact up

theorem diagonal_link {z : RootAddress} {m : Nat}
    (h : Bad (Expr.seed (m+1)) z) (hy : z.column = 0)
    {k : Nat} (hk : k < z.layer) {i j : Nat} (l : i < j) :
    Link (Bad.copies h k) i i j := by
  let C := badAtLowerContext _ (Bad.edge h) hk
  have eq : Bad.copies h k = C.toRowMountain := by
    simp only [Bad.copies,expandedMountain,hk,↓reduceDIte,C]
  rw [eq]
  induction l with
  | refl => exact cone_diagonal C hy rfl _
  | @step j lt ih =>
    exact ih.trans ((cone_diagonal C hy rfl j).mono (Nat.le_of_lt lt))

def LayerBound (s : Expr) (m : Nat) : Prop :=
  ∀ {k r j p}, j < length s → ((graph s k).row r).parent j = some p → k < m

theorem layer_bound (s : Expr) : LayerBound s (sequenceBound s.values-1) := by
  intro k r j p _ e
  apply Nat.lt_of_not_ge
  intro h
  have hn := sequence_layers_no_parents s.values s.legal (k:=k) (by omega) j
  have hh : (graph s k).height j ≤ 0 := ((graph s k).parent_none_iff _ _).mp hn
  have := (graph s k).parent_source e
  omega

theorem embeds_diagonal (s : Expr) {m : Nat} (range : LayerBound s m) :
    Embeds s (expand (Expr.seed (m+1)) (length s)) := by
  obtain ⟨z,h,hk,hy⟩ := diagonal_root m
  have len : length (expand (Expr.seed (m+1)) (length s)) = 1 + length s := by
    rw [h.width]
    change 1 + length s * (1 - z.column) = 1 + length s
    rw [hy, Nat.sub_zero,Nat.mul_one]
  refine ⟨id,fun {_} hc => ?_, fun e _ => e,?_⟩
  · simp only [id,len]
    omega
  intro k r j p hj hp
  have up : k < z.layer := Nat.lt_of_lt_of_le (range hj hp) hk
  have l := ((graph s k).row r).parent_left hp
  have hl := diagonal_link h hy up l
  have hr : (graph s k).rootAt r j ≤ p := by
    rw [(graph s k).rootAt_of_parent hp]
    exact (graph s k).rootAt_le r p
  exact Agrees.link (Agrees.flip (h.agree (length s))) (by simp only [id,len]; omega) (hl.mono hr)

end OneY.Normalization

#print axioms OneY.Normalization.embeds_diagonal
