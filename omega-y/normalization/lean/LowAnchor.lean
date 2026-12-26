import LowFlat

/-!
A block begins with a cut. Paths from earlier columns into this
cut agree with those into the original root. This is the induction
invariant for adjoining another complete block.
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
variable {j i q m k : Nat} {a b : Row}
local notation "y₀" => p.root.column
local notation "μ" => push p.root.column w.off
local notation "ξ" => p.root.column + w.off

structure Valid (w : Packet p B) : Prop where
  small : MountainKeyDimension p.initial 1
  anchor : ∀ {a : Row} {i}, i < p.root.column →
    (Walk (Frame.ofMountain B) a i (p.root.column + w.off) ↔
      Walk (Frame.ofMountain p.reduced) a i p.root.column)

theorem Valid.root (h : w.Valid) : w.RootPaths := by
  intro a x y c e
  exact (h.anchor (show x.val < p.root.column from
    (show x.val < y.val from e.lt (Cut.l p).toOrdered).trans_eq c)).mpr
    ⟨x,y,rfl,c,e⟩

theorem Valid.target (h : w.Valid) : Supported (G) 1 := by
  have d : MountainKeyDimension B 1 := by
    rw [w.after]
    exact p.physicalBlock_key_dimension w.pos h.small _
  exact d
theorem Valid.source (h : w.Valid) : Supported (F) 1 :=
  p.reduced_key_dimension w.pos h.small

theorem Valid.up (h : w.Valid) (s : w.Maps u z) {d : Nat} :
    (Row.bump ((G).height z) d).coeff 1 = (Row.bump ((F).height u) d).coeff 1 := by
  rcases lt_trichotomy d 1 with f|rfl|f
  · rw [Row.coeff_bump_high f,Row.coeff_bump_high f,s.band h.small]
  · rw [Row.coeff_bump_at,Row.coeff_bump_at,s.band h.small]
  · rw [Row.coeff_bump_low f,Row.coeff_bump_low f]

theorem Valid.between (h : w.Valid) (s : w.Maps u z)
    (l : (F).height u < a) (r : a ≤ (G).height z) :
    Short a ∧ a.coeff 1 = ((F).height u).coeff 1 := by
  have tu : Short ((F).height u) := h.source u
  have tz : Short ((G).height z) := h.target z
  have ta := tz.mono r
  exact ⟨ta,le_antisymm (((ta.stem tz).coeff_le r).trans_eq (s.band h.small))
    ((tu.stem ta).coeff_le l.le)⟩

include w in
theorem same : Shared p.reduced B p.reduced.size := fun i hi => (w.preserved i hi).symm

theorem cut_coord (w : Packet p B) : push p.root.column w.off p.root.column =
    p.root.column + w.off := if_neg (lt_irrefl _)

end Packet

end OmegaY.Normalization.Low
