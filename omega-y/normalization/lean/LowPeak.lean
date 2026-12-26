import LowDecrement

/-!
# Reading the bad root and the exact seam on the projected table
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {a : Row} {i j k q : Nat}
local notation "I" => Frame.ofMountain p.initial
local notation "R" => Frame.ofMountain p.reduced

open OneY.Normalization (Table)

theorem last_left {F : Frame} {x y z : Fin F.width} (n : F.Normal) (s : Leg F a x z)
    (r : Path F a y z) : y ≤ x := by
  cases r with
  | one e => exact (e.left_unique s n).le
  | step p e => exact (p.lt n.toOrdered).le.trans (e.left_unique s n).le

namespace Cut

theorem at_height (g : RootGeometry p) (r : Walk (I) p.lastTop.row i front.length) :
    i ≤ p.root.column := by
  obtain ⟨x,y,rfl,c,w⟩ := r
  have e : y = g.topNode.1 := Fin.ext (c.trans g.top_column.symm)
  subst y
  rw [← root_col g]
  exact last_left (n p) (top_leg g) w

theorem peak (g : RootGeometry p) (s : Short p.lastTop.row) :
    ∃ q, (board (n p)).Peak front.length (p.lastTop.row.coeff 1) q p.root.column := by
  obtain ⟨q,h⟩ := trace_of_path (n p) (Path.one (top_leg g))
  refine ⟨q.val,?_,?_⟩
  · rw [← root_col g,← g.top_column]
    exact h.bit s
  rintro k r j ⟨t,x,y,a,rfl,rfl,cy,w,rfl,l⟩
  have eq : y = g.topNode.1 := Fin.ext (cy.trans g.top_column.symm)
  subst y
  have b : a ≤ p.lastTop.row := initial_bounded g ⟨_,_,rfl,g.top_column,l.right⟩
  refine ⟨(w.stem s).coeff_le b,?_,?_⟩
  · exact fun e => (show t ≤ q by
      by_contra! f
      exact b.not_gt (h.before l (n p) (s.band w e.symm) f))
  intro e d
  have ec := Fin.ext d
  subst t
  have r := l.port.unique h.port (n p) (w.band s e)
  subst a
  rw [← root_col g]
  exact last_left (n p) (top_leg g) l.right

theorem high_unchanged (h : 1 < last) (g : RootGeometry p) (s : ¬ Short p.lastTop.row) :
    board (l p) = board (n p) := by
  refine Table.column_ext (shared_board _ _ (shared_symm (share p))) ?_ ?_ ?_
  · change p.reduced.size = front.length + 1
    simp [build_size p.reduced_build]
  · change p.initial.size = front.length + 1
    simp [build_size p.initial_build]
  intro k q i
  have lt (a : Row) (r : Short a) : a < p.lastTop.row :=
    lt_of_not_ge fun d => s (r.mono d)
  exact ⟨move_bit (l p) (n p) (shared_symm (share p)) le_rfl
      (fun a r => (lower_walk h g (lt a r)).mp),
    move_bit (n p) (l p) (share p) le_rfl
      (fun a r => (lower_walk h g (lt a r)).mpr)⟩

theorem same_left (h : 1 < last) (g : RootGeometry p) (lt : i < p.root.column) :
    Bit (R) k q i front.length ↔ Bit (I) k q i p.root.column :=
  ⟨move_bit (l p) (n p) (shared_symm (share p)) le_rfl (fun _ _ => (walks_left h g lt).mp),
    move_bit (n p) (l p) (share p) p.root_before_last.le (fun _ _ => (walks_left h g lt).mpr)⟩

theorem strict_iff (h : 1 < last) (g : RootGeometry p) (ge : p.root.column ≤ i) :
    Bit (R) k q i front.length ↔
    ∃ a, Short a ∧ a.coeff 1 = k ∧ Start (I) a q i ∧
      Walk (I) a i front.length ∧ a < p.lastTop.row := by
  constructor
  · intro u
    obtain ⟨a,s,rfl,t,w⟩ := (bit_named (l p)).mp u
    have lt := right_below h g ge w
    exact ⟨a,s,rfl,t.copy (l p) (w.lt (l p)) (fun _ _ z =>
      shared_walk (l p) (n p) (shared_symm (share p)) z),
      (lower_walk h g lt).mp w,lt⟩
  rintro ⟨a,s,rfl,t,w,lt⟩
  exact (bit_named (l p)).mpr ⟨a,s,rfl,t.copy (n p) (w.lt (n p))
    (fun _ _ z => shared_walk (n p) (l p) (share p) z),(lower_walk h g lt).mpr w⟩

theorem seam (h : 1 < last) (g : RootGeometry p) (s : Short p.lastTop.row)
    {r : Nat} (z : (board (n p)).Peak front.length (p.lastTop.row.coeff 1)
      r p.root.column) : board (l p) = z.down := by
  refine Table.column_ext ((shared_board _ _ (shared_symm (share p))).trans z.down_same.symm)
    ?_ z.down_n ?_
  · change p.reduced.size = front.length + 1
    simp [build_size p.reduced_build]
  intro k q i
  rcases lt_or_ge i p.root.column with lt|ge
  · exact (same_left h g lt).trans (z.left_iff lt).symm
  rw [z.right_iff ge]
  change Bit (R) k q i _ ↔ Bit (I) k q i _ ∧ _
  rw [strict_iff h g ge]
  obtain ⟨b,u,d,y,w⟩ := (bit_named (n p)).mp z.bit
  obtain ⟨rb,xb,jb,er,ex,ej,t⟩ := y.trace w (n p)
  have bt : b = p.lastTop.row := by
    obtain ⟨r0,v⟩ := trace_of_path (n p) (Path.one (top_leg g))
    have e : jb = g.topNode.1 := Fin.ext (ej.trans g.top_column.symm)
    subst jb
    by_contra! ne
    have l' := lt_of_le_of_ne (initial_bounded g w) ne
    have low := (t.order v (n p) u s).mp l'
    have dl := (low.resolve_left (not_lt_of_ge d.ge)).2
    have zz := z.high (show (board (n p)) (p.lastTop.row.coeff 1) r0.val
      p.root.column front.length by rw [← root_col g,← g.top_column]; exact v.bit s)
    exact (show rb.val < r0.val from dl).not_ge (er.symm ▸ zz.2.1 rfl)
  subst b
  constructor
  · rintro ⟨a,l',rfl,y',w',lt⟩
    refine ⟨(bit_named (n p)).mpr ⟨_,l',rfl,y',w'⟩,?_⟩
    rintro ⟨_,d',rfl⟩
    obtain ⟨ra,xa,ja,cr,_,_,v⟩ := y'.trace w' (n p)
    rw [Fin.ext (cr.trans er.symm)] at v
    exact lt.ne (v.port.unique t.port (n p) (l'.band s d'))
  rintro ⟨i',neg⟩
  obtain ⟨a,l',rfl,y',w'⟩ := (bit_named (n p)).mp i'
  refine ⟨_,l',rfl,y',w',lt_of_le_of_ne (initial_bounded g w') ?_⟩
  intro eq
  subst a
  obtain ⟨ra,xa,ja,cr,_,cj,v⟩ := y'.trace w' (n p)
  rw [Fin.ext (cj.trans ej.symm)] at v
  exact neg ⟨le_antisymm (at_height g w') ge,rfl,
    cr.symm.trans ((congrArg Fin.val (v.unique t (n p) rfl)).trans er)⟩

end Cut

end OmegaY.Normalization.Low
