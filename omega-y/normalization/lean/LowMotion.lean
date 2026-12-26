import LowRoots

/-!
Rightward transport of an entire physical row path. The hypothesis
on paths into the moving cut will follow by induction on the block.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}

namespace Packet
variable {w : Packet p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

def RootPaths (w : Packet p B) : Prop :=
  ∀ {α} {x y : Fin (F).width}, y.val = p.root.column → Path F α x y →
    ∃ i j : Fin (G).width, i.val = x.val ∧ j.val = p.root.column + w.off ∧ Path G α i j

theorem Maps.terminal (s : w.Maps u z) (ru : Real u) (h : (F).upper u = none) :
    (G).upper z = none := by
  have rz := s.real ru
  cases s with
  | fixed _ e =>
    rw [Executable.ref_injective _ (e.trans (w.preserved.mapNode_ref u).symm)]
    exact w.preserved.mapNode_upper_none h
  | copied l a e => exact (Maps.copied l a e).top ru l h
  | base a e =>
    have n := build_normal_of_success p.reduced_build
    have no : (F).P u = none := by
      cases hp : (F).P u with
      | none => rfl
      | some v =>
        obtain ⟨t,ht⟩ := n.upper_of_parent hp
        rw [h] at ht
        contradiction
    have eq : (G).P z = ((F).P u).map w.preserved.mapNode := by
      rcases lt_trichotomy u.2.val p.root.index with low | same | high
      · obtain ⟨t,ht⟩ := p.root_upper_of_before_badRoot a.source_column low
        rw [h] at ht
        contradiction
      · exact w.root_at a e same
      · exact w.root_high a e ru high
    rw [no,Option.map_none] at eq
    cases f : (G).upper z with
    | none => rfl
    | some t =>
      obtain ⟨q,hq,_⟩ := w.normal.upper_step z t rz f
      rw [eq] at hq
      contradiction

theorem root_bump (a : w.Root u) (e : ref z = a.reference) (hp : (F).P u = some v) :
    Row.bump ((G).height z) (Row.jump ((F).height u) ((F).height v)) = (F).aboveHeight u := by
  have n := build_normal_of_success p.reduced_build
  obtain ⟨t,ht⟩ := n.upper_of_parent hp
  have lt := w.state.root_endpoint_below_upper w.pos a hp ht
  rw [← aboveHeight_of_upper ht,n.above_row hp,Row.B] at lt
  rw [n.above_row hp,Row.B,show (G).height z = a.target.row from
    congrArg Cell.row (root_cell a e)]
  exact (Row.bump_eq_of_jump_le (Row.jump_le_of_lt_bump a.target_lower lt)).symm

theorem root_upper (rp : w.RootPaths) (a : w.Root u) (e : ref z = a.reference)
    (hp : (F).P u = some v) :
    ∃ t, (G).upper z = some t ∧ (G).height t = (F).aboveHeight u := by
  have n := build_normal_of_success p.reduced_build
  have ru := (parent_below n hp rfl).1.real
  have rz := (Maps.base a e).real ru
  rcases lt_or_ge u.2.val p.root.index with low|high
  · obtain ⟨t,ht⟩ := n.upper_of_parent hp
    have cz : z.1.val = w.start.size - 1 := (congrArg Ref.column e).trans a.reference_column
    have run : below B z.1.val ((F).height t) = .ok (ref z) := by
      rw [cz,e,w.state.start_preserved.below (by rw [w.state.start_size]; omega)]
      exact w.state.low_root_endpoint_below w.pos a ru low ht
    have lt : (G).height z < (F).height t := by
      rw [show (G).height z = a.target.row from congrArg Cell.row (root_cell a e)]
      exact w.state.root_endpoint_below_upper w.pos a hp ht
    have bz := selector_below rz lt run
    have path : Path F ((F).height t) v.1 u.1 := .one ⟨u,v,rfl,rfl,hp,aboveHeight_of_upper ht⟩
    obtain ⟨_,_,_,cj,s⟩ := rp a.source_column path
    obtain ⟨q,y,_,cy,seg⟩ := s.segment w.normal
    rw [w.boundary] at cz
    have id := bz.unique seg.child w.normal.toOrdered (cy.trans (Fin.ext (cj.trans cz.symm)))
    subst y
    obtain ⟨b,hb⟩ := w.normal.upper_exists z rz
      (lt_of_le_of_lt (w.normal.real_positive q seg.parent.real) seg.smaller)
    exact ⟨_,hb,(aboveHeight_of_upper hb).symm.trans
      (seg.upper.trans (aboveHeight_of_upper ht).symm)⟩
  · have eq : (G).P z = ((F).P u).map w.preserved.mapNode := by
      rcases high.eq_or_lt with same|gt
      · exact w.root_at a e same.symm
      · exact w.root_high a e ru gt
    rw [hp,Option.map_some] at eq
    obtain ⟨t,ht⟩ := w.normal.upper_of_parent eq
    refine ⟨_,ht,?_⟩
    rw [← aboveHeight_of_upper ht,w.normal.above_row eq,Row.B,w.preserved.mapNode_height,
      ← root_bump a e hp,show (G).height z = a.target.row from congrArg Cell.row (root_cell a e),
      w.state.root_endpoint_parent_jump w.pos a hp]

theorem Maps.above (s : w.Maps u z) (rp : w.RootPaths) (hp : (F).P u = some v) :
    ∃ t, (G).upper z = some t ∧
      (G).height t = Row.bump ((G).height z) (Row.jump ((F).height u) ((F).height v)) := by
  have n := build_normal_of_success p.reduced_build
  rcases lt_or_ge p.root.column u.1.val with right|left
  · obtain ⟨r,_,f,j⟩ := s.edge right hp
    obtain ⟨t,ht⟩ := w.normal.upper_of_parent f
    refine ⟨_,ht,?_⟩
    rw [← aboveHeight_of_upper ht,w.normal.above_row f,Row.B,j]
  · cases s with
    | fixed _ e =>
      obtain ⟨t,ht⟩ := n.upper_of_parent hp
      rw [Executable.ref_injective _ (e.trans (w.preserved.mapNode_ref u).symm)]
      refine ⟨_,w.preserved.mapNode_upper ht,?_⟩
      rw [w.preserved.mapNode_height,w.preserved.mapNode_height,← aboveHeight_of_upper ht,
        n.above_row hp,Row.B]
    | base a e => rw [root_bump a e hp]; exact root_upper rp a e hp
    | copied l _ _ => exact (not_lt_of_ge left l).elim

theorem Maps.below (s : w.Maps u z) (rp : w.RootPaths) {d : Nat}
    (b : Below F (Row.bump ((F).height u) d) u) :
    Below G (Row.bump ((G).height z) d) z := by
  refine ⟨s.real b.real, Row.lt_bump _ _,?_⟩
  intro t ht
  cases f : (F).upper u with
  | none => rw [s.terminal b.real f] at ht; contradiction
  | some q =>
    obtain ⟨v,hp,row,_⟩ := (build_normal_of_success p.reduced_build).upper_step _ _ b.real f
    obtain ⟨r,hr,eq⟩ := s.above rp hp
    have le := b.barrier q f
    rw [row,Row.B] at le
    rw [Option.some.inj (ht.symm.trans hr),eq]
    exact Row.bump_mono_exponent _ ((Row.bump_strictMono_exponent _).le_iff_le.mp le)

theorem Maps.leg (s : w.Maps u z) (t : w.Maps v r) (rp : w.RootPaths)
    {a : Row} {d : Nat} (hp : (F).P u = some v) (row : (F).aboveHeight u = Row.bump a d) :
    Row.bump ((G).height r) d = Row.bump ((G).height z) d ∧
    Path G (Row.bump ((G).height r) d) r.1 z.1 := by
  have n := build_normal_of_success p.reduced_build
  have degree := (segment_of_parent n hp row).jump_eq
  rcases lt_or_ge p.root.column u.1.val with right|left
  · obtain ⟨q,t',f,j⟩ := s.edge right hp
    have e := t.unique t'
    subst q
    have eq := Row.bump_eq_of_jump_le (j.trans degree).le
    refine ⟨eq.symm,.one ⟨z,r,rfl,rfl,f,?_⟩⟩
    rw [w.normal.above_row f,Row.B,j,degree,eq]
  · have less : v.1.val < p.root.column := lt_of_lt_of_le (P_column_lt n.toOrdered hp) left
    have id := t.unique (.fixed less (w.preserved.mapNode_ref v))
    have col : r.1.val = v.1.val := by rw [id,w.preserved.mapNode_column]
    have eq : Row.bump ((G).height r) d = Row.bump a d := by
      rw [id,w.preserved.mapNode_height,← row,n.above_row hp,Row.B,← degree]
      exact (Row.bump_eq_of_jump_le le_rfl).symm
    rw [eq]
    have path : Path F (Row.bump a d) v.1 u.1 := .one ⟨u,v,rfl,rfl,hp,row⟩
    cases s with
    | fixed low e =>
      have sh : Shared p.reduced B p.reduced.size := fun _ l => (w.preserved _ l).symm
      obtain ⟨i,j,ci,cj,h⟩ := sh.path n w.normal path u.1.isLt
      have col' : z.1.val = u.1.val := congrArg Ref.column e
      refine ⟨?_,?_⟩
      · rw [show (G).height z = (F).height u from congrArg Cell.row (fixed_cell w e),
          ← row,n.above_row hp,Row.B,degree]
      · rwa [Fin.ext (col.trans ci.symm),Fin.ext (col'.trans cj.symm)]
    | base b e =>
      obtain ⟨i,j,ci,cj,h⟩ := rp b.source_column path
      have col' := (Maps.base b e).address
      rw [b.source_column,push,if_neg (lt_irrefl _)] at col'
      refine ⟨?_,?_⟩
      · rw [← degree,root_bump b e hp,row,degree]
      · rwa [Fin.ext (col.trans ci.symm),Fin.ext (col'.trans cj.symm)]
    | copied l _ _ => exact (not_lt_of_ge left l).elim

theorem Maps.path (s : w.Maps u z) (t : w.Maps v r) (rp : w.RootPaths)
    {a : Row} {d : Nat} {x y : Fin (F).width}
    (h : Path F (Row.bump a d) x y)
    (cu : u.1 = x) (cv : v.1 = y)
    (bu : Below F (Row.bump a d) u) (bv : Below F (Row.bump a d) v) :
    Row.bump ((G).height z) d = Row.bump ((G).height r) d ∧
    Path G (Row.bump ((G).height z) d) z.1 r.1 := by
  have n := build_normal_of_success p.reduced_build
  induction h generalizing v r with
  | one edge =>
    obtain ⟨q,b,cb,cq,f,row⟩ := edge
    obtain ⟨bq,bb⟩ := parent_below n f row
    have eq := bv.unique bq n.toOrdered (cq.trans cv.symm)
    have eb := bu.unique bb n.toOrdered (cb.trans cu.symm)
    subst q b
    exact t.leg s rp f row
  | step prev edge ih =>
    obtain ⟨q,b,cb,cq,f,row⟩ := edge
    obtain ⟨bq,bb⟩ := parent_below n f row
    have eq := bv.unique bq n.toOrdered (cq.trans cv.symm)
    subst q
    obtain ⟨m,tm⟩ := w.total bb.real
    obtain ⟨e,l⟩ := ih tm cb bb
    obtain ⟨g,k⟩ := t.leg tm rp f row
    exact ⟨e.trans g,l.trans (e.symm ▸ k)⟩

theorem Maps.relay (s : w.Maps u z) (rp : w.RootPaths) {d : Nat} {y : Fin (F).width}
    (bu : Below F (Row.bump ((F).height u) d) u)
    (h : Path F (Row.bump ((F).height u) d) u.1 y) :
    ∃ v r, w.Maps v r ∧ v.1 = y ∧ Below F (Row.bump ((F).height u) d) v ∧
      Row.bump ((G).height z) d = Row.bump ((G).height r) d ∧
      Path G (Row.bump ((G).height z) d) z.1 r.1 := by
  obtain ⟨v,c,b,_⟩ := (h.ready (build_normal_of_success p.reduced_build)).2
  obtain ⟨r,t⟩ := w.total b.real
  exact ⟨v,r,t,c,b,s.path t rp h rfl c bu b⟩

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Maps.path
