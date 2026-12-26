import ScaleCompose

/-!
The complete physical run has precisely the ancestry table
specified by the multi-scale slide formula, for every finite count.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
theorem read_eq {A B : Mountain}
    (n : (Frame.ofMountain A).Normal) (o : Disciplined (Frame.ofMountain A))
    (g : (Frame.ofMountain B).Normal) (y : Disciplined (Frame.ofMountain B))
    (e : A = B) : read n o = read g y := by
  subst A
  rfl

namespace Motion
variable {w : Packet p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}
  {j i q m k : Nat} {a b : Row} {g h : Addr}
local notation "y₀" => p.root.column
local notation "μ" => push p.root.column w.off
local notation "ξ" => p.root.column + w.off
local notation "X" => ofBuild p.reduced_build
local notation "Y" => out w

theorem preserve (w : Packet p B) :
    Table.Same (out w) (fullBlock p w.pos w.k)
      (Table.border front.length p.root.column w.k + 1) := by
  have e := w.state.start_preserved
  rw [w.before] at e
  exact shared_table _ _ (fun i t => e i
    ((show i < Splice.blockWidth front.length p.root.column w.k + 1 from t).trans_eq
      (p.physicalBlock_size w.pos w.k).symm))

theorem root_of (s : (X).Tiles (Y) y₀ front.length w.k) :
    Agree (col (X) y₀) (col (Y) (ξ)) y₀ := by
  have q := s.block _ le_rfl
  have l : p.root.column + w.off = push y₀ (w.k * (front.length-y₀)) front.length := by
    rw [w.off_eq,Nat.succ_mul,push_right p.root_before_last.le]
    have := p.root_before_last
    omega
  rw [l]
  intro g i t
  refine ((same_past (p:=p) w.pos) t).trans ?_
  change (X) g i front.length ↔ (Y) g i _
  have r : i < p.root.column := t
  constructor
  · intro e
    have b := q.carry (Nat.lt_succ_self _) e
    rwa [map_left (Table.valid e) ((Table.size e).trans r),push_left r] at b
  intro e
  have b := (q.base (h:=g) (i:=i) (Nat.lt_succ_self front.length))
  rw [map_left (Table.valid e) ((Table.size e).trans r),push_left r] at b
  exact b.mp e

theorem next (s : (X).Tiles (Y) y₀ front.length w.k) :
    (X).Slide (Y) y₀ w.off (front.length+1) :=
  Table.slide_of_parent (Table.Anchor.basic (order w) (before w) (root_of s))
    (fun _ => carry w) (fun l _ => parent w l)

theorem step (s : (X).Tiles (fullBlock p w.pos w.k) y₀ front.length w.k) :
    (X).Tiles (Y) y₀ front.length (w.k+1) := by
  have t := s.earlier (preserve w)
  refine ⟨t.start,?_⟩
  intro k l
  rcases l.eq_or_lt with rfl|v
  · rw [← w.off_eq]
    exact next t
  exact t.block _ (Nat.le_of_lt_succ v)

theorem tiles (p : Preparation front last) (pos : 1 < last) (k : ℕ) :
    (ofBuild p.reduced_build).Tiles (fullBlock p pos k) p.root.column front.length k := by
  induction k with
  | zero =>
    have eq : fullBlock p pos 0 = ofBuild p.reduced_build :=
      read_eq _ _ _ _ (p.physicalBlock_zero pos)
    rw [eq]
    exact Table.Tiles.initial _ _ _
  | succ k ih =>
    obtain ⟨w,e⟩ := Packet.exists_run p pos k
    have s := step (w:=w) (by rw [e]; exact ih)
    rw [e] at s
    exact s

end Motion

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Motion.tiles
