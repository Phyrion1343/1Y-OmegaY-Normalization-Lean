import LowStationary

/-!
The complete run tiles the lowered table. The same tile rule
determines the output of the original numerical 1-Y expansion,
with the very same copy count.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
open OneY.Normalization
variable {s : ZeroY.Expr} {x k q y n : Nat}

theorem board_eq {A C : Mountain} (r : (Frame.ofMountain A).Normal)
    (s : (Frame.ofMountain C).Normal) (eq : A = C) : board r = board s := by
  subst A
  rfl

theorem tiles (p : Preparation front last) (pos : 1 < last)
    (d : MountainKeyDimension p.initial 1) (n : Nat) :
    (board (Cut.l p)).Tiles (board (block_normal p pos n)) p.root.column front.length n := by
  induction n with
  | zero =>
    have eq : board (block_normal p pos 0) = board (Cut.l p) := by
      exact board_eq _ _ (p.physicalBlock_zero pos)
    rw [eq]
    exact Table.Tiles.initial _ _ _
  | succ k ih =>
    obtain ⟨w,c⟩ := Packet.exists_run p pos k
    have pre : PreservesColumns (p.physicalBlock pos k) (p.physicalBlock pos (k+1)) := by
      have e := w.state.start_preserved
      rw [w.before,c] at e
      exact e
    have share : Shared (p.physicalBlock pos k) (p.physicalBlock pos (k+1))
        (Table.border front.length p.root.column k + 1) := by
      intro i l
      exact (pre i ((show i < Splice.blockWidth front.length p.root.column k + 1 from l).trans_eq
        (p.physicalBlock_size pos k).symm)).symm
    have mt := ih.earlier (shared_board (block_normal p pos k) w.normal share).symm
    refine ⟨mt.start,?_⟩
    intro b l
    rcases l.eq_or_lt with rfl|lt
    · have r := (w.valid d).slide
      rw [w.off_eq,c] at r
      exact r
    exact mt.block _ (Nat.le_of_lt_succ lt)

theorem one_tiles {R T : Table} (c : R = code s) (w : OneY.Normalization.length s = x+1)
    (p : R.Peak x k q y) (h : Table.Tiles p.down T y x n)
    (wide : Table.border x y n ≤ T.n) :
    T.take (Table.border x y n) = code (OneY.Numeric.expand s n) := by
  subst R
  have e : x = OneY.Normalization.length s - 1 := by omega
  subst x
  cases hz : OneY.Numeric.findBadRoot s.values s.legal (OneY.Normalization.length s-1) with
  | none => exact False.elim (blank_of_none hz p.bit)
  | some z =>
    obtain ⟨rfl,rfl,rfl⟩ := p.unique (Bad.peak hz)
    have eq := h.agree (Bad.tiles hz n) p.left
    have e : (OneY.Numeric.expand s (n+1)).take (OneY.Normalization.length (OneY.Numeric.expand s n)) =
        OneY.Numeric.expand s n :=
      ZeroY.Expr.ext (OneY.Numeric.expandValues_nested_take _ _ (Nat.le_succ _))
    have g : (code (OneY.Numeric.expand s (n+1))).take (OneY.Normalization.length (OneY.Numeric.expand s n)) =
        code (OneY.Numeric.expand s n) := by rw [← code_take,e]
    rw [Bad.size hz] at g
    apply Table.take_eq _ wide (Bad.size hz n)
    rw [← g]
    exact (eq.restrict (Nat.le_succ _)).trans (Table.take_same _ _).symm


theorem origin_tiles (p : Preparation front last) (pos : 1 < last)
    (d : MountainKeyDimension p.initial 1) (word : s.values = front ++ [last]) (n : Nat) :
    (board (block_normal p pos n)).take (Table.border front.length p.root.column n) =
      code (OneY.Numeric.expand s n) := by
  obtain ⟨g⟩ := p.root_geometry pos
  have z : Short p.lastTop.row := by
    rw [← Cut.height g]
    exact (show Supported (Frame.ofMountain p.initial) 1 from d) _
  obtain ⟨q,r⟩ := Cut.peak g z
  have co : board (Cut.n p) = code s := numerical (s := s)
    (by rw [word]; exact p.initial_build) d
  have le : OneY.Normalization.length s = front.length+1 := by
    change s.values.length = _
    simp [word]
  have wide : Table.border front.length p.root.column n ≤ (board (block_normal p pos n)).n :=
    Nat.le_of_lt (show Table.border front.length p.root.column n <
      (p.physicalBlock pos n).size by rw [p.physicalBlock_size]; exact Nat.lt_succ_self _)
  have tile := tiles p pos d n
  rw [Cut.seam pos g z r] at tile
  exact one_tiles co le r tile wide

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.origin_tiles
