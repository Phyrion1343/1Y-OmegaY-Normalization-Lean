import LowSuffix

/-!
# Exact two-sided description of paths after decrement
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

namespace Cut

theorem before_height (g : RootGeometry p) {u : (I).Node}
    (c : u.1.val = front.length) :
    (I).height u ≤ p.lastTop.row := by
  rw [← height g]
  apply column_le (n p) (Fin.ext (c.trans g.top_column.symm))
  intro v e
  have i := (upper_spec e).2
  have l : v.2.val < (I).length g.topNode.1 := by
    have h := v.2.isLt
    rwa [← (upper_spec e).1]
  have := g.top_last
  omega

theorem back_cell (h : 1 < last) (g : RootGeometry p)
    {v : (R).Node} (c : v.1.val = front.length) (z : (R).height v < p.lastTop.row) :
    ∃ u : (I).Node, ref v = ref u ∧ (R).cell v = decCell ((I).cell u) := by
  obtain ⟨w,refw,cw,e⟩ := p.reduced_exact_root_suffix h g
  have cv : v.1 = w.1 := Fin.ext (c.trans ((congrArg Ref.column refw).trans g.lower_column).symm)
  have u0 : (R).height v ≤ (R).height w := by
    by_contra! r
    have mem : (R).cell v ∈ upperSuffix p.reduced w := (suffix_mem (l p)).mpr ⟨r,v,cv,rfl⟩
    rw [e] at mem
    obtain ⟨lt,u,cu,d⟩ := (suffix_mem (n p)).mp mem
    have eq : (I).height u = (R).height v := congrArg Cell.row d
    exact lt.not_ge (eq.symm.trans_le ((root_below g).maximal (n p).toOrdered cu (eq.trans_lt z)))
  have index : v.2.val ≤ w.2.val := by
    rcases v with ⟨i,d⟩
    dsimp only at cv
    subst i
    exact ((l p).rows_strict w.1).le_iff_le.mp u0
  have iw : w.2.val = g.lower.2.val := congrArg Ref.index refw
  let u : (I).Node := ⟨g.lower.1,⟨v.2.val,lt_of_le_of_lt (index.trans iw.le) g.lower.2.isLt⟩⟩
  have low : (I).height u ≤ (I).height g.lower :=
    ((n p).rows_strict _).monotone (show u.2 ≤ g.lower.2 from index.trans iw.le)
  have r : ref v = ref u := by
    unfold ref
    simp only [u,c,g.lower_column]
  refine ⟨u,r,?_⟩
  have f := p.reduced_below_top_cell h u g.lower_column (low.trans_lt g.lower_lt_top)
  rw [← r,cellAt_of_frame_node] at f
  exact Except.ok.inj f

theorem below (h : 1 < last) (g : RootGeometry p)
    (b : a < p.lastTop.row) :
    Edge (R) a i front.length ↔ Edge (I) a i front.length := by
  rw [edge_iff (l p),edge_iff (n p)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,c,rfl,t⟩
    obtain ⟨u,w,d⟩ := back_cell h g c b
    rw [d] at t
    exact ⟨u,(congrArg Ref.column w).symm.trans c,
      ((congrArg Cell.row d).trans (decCell_row _)).symm,t⟩
  rintro ⟨u,c,rfl,t⟩
  obtain ⟨v,w,d⟩ := frame_node_of_cellAt (p.reduced_below_top_cell h u c b)
  refine ⟨v,(congrArg Ref.column w).trans c,(congrArg Cell.row d).trans (decCell_row _),?_⟩
  rw [d]
  exact t

theorem lower_walk (h : 1 < last) (g : RootGeometry p) (b : a < p.lastTop.row) :
    Walk (R) a i front.length ↔ Walk (I) a i front.length := by
  exact ⟨fun w => walk_copy (l p) w (fun _ => (below h g b).mp)
      (fun _ _ => shared_move (l p) (n p) (shared_symm (share p))),
    fun w => walk_copy (n p) w (fun _ => (below h g b).mpr)
      (fun _ _ => shared_move (n p) (l p) (share p))⟩

theorem upper_walk (h : 1 < last) (g : RootGeometry p) (b : p.lastTop.row ≤ a) :
    Walk (R) a i front.length ↔ Walk (I) a i p.root.column := by
  exact ⟨fun w => walk_copy (l p) w (fun _ => (side h g b).mp)
      (fun _ _ => shared_move (l p) (n p) (shared_symm (share p))),
    fun w => walk_copy (n p) w (fun _ => (side h g b).mpr)
      (fun _ _ v => shared_move (n p) (l p) (share p) (v.trans p.root_before_last))⟩

theorem walks_left (h : 1 < last) (g : RootGeometry p) (lt : i < p.root.column) :
    Walk (R) a i front.length ↔ Walk (I) a i p.root.column := by
  rcases lt_or_ge a p.lastTop.row with z|z
  · exact (lower_walk h g z).trans (walk_inherit (n p) (edge g).walk lt z.le)
  exact upper_walk h g z

theorem initial_bounded (g : RootGeometry p) (r : Walk (I) a i front.length) :
    a ≤ p.lastTop.row := by
  obtain ⟨x,y,_,cy,w⟩ := r
  obtain ⟨v,c,_,rfl⟩ := w.occurs (n p)
  exact before_height g ((congrArg Fin.val c).trans cy)

theorem right_below (h : 1 < last) (g : RootGeometry p) (lt : p.root.column ≤ i)
    (w : Walk (R) a i front.length) : a < p.lastTop.row :=
  lt_of_not_ge fun l => (show i < p.root.column from
    ((upper_walk h g l).mp w).lt (n p)).not_ge lt

end Cut

end OmegaY.Normalization.Low
