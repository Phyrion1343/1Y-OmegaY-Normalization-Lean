import LowIncoming

/-!
An arbitrary target path reflects to an old one after contraction
of the interval between the two roots. Splitting the last edge is
sufficient, since the earlier part is exactly an ancestor path in the
parent's column.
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
open OneY.Normalization (pull pull_push push_strict)
local notation "π₀" => pull p.root.column w.off
variable {e : RealStoredEdge (Frame.ofMountain B)}

theorem Valid.early (h : w.Valid) (c : j ≤ p.root.column) (l : i < p.root.column)
    (f : Bit G k q i (μ j)) : Bit F k q i j := by
  have b := p.root_before_last
  have s := p.reduced_size_eq
  rcases c.eq_or_lt with rfl|g
  · rw [w.cut_coord] at f
    obtain ⟨a,t,rfl,r,p'⟩ := (bit_named w.normal).mp f
    refine (bit_named (Cut.l p)).mpr ⟨a,t,rfl,
      r.copy w.normal (show i < p.reduced.size by omega) ?_,(h.anchor l).mp p'⟩
    exact fun _ _ d => shared_walk w.normal (Cut.l p) (shared_symm w.same) d
  rw [push,if_pos g] at f
  exact (shared_board (Cut.l p) w.normal w.same (show j < p.reduced.size by omega)).mpr f

theorem in_gap (l : p.root.column ≤ i) (r : i < ξ) :
    π₀ i = p.root.column := by
  rw [pull,if_neg (not_lt_of_ge l)]
  omega

theorem Valid.back (h : w.Valid) {j : Nat} (f : Bit G k q i (μ j))
    (c : p.root.column < j ∨ i < p.root.column) :
    Bit F k (π₀ q) (π₀ i) j ∧
      (p.root.column ≤ i → i < ξ → Bit G k q i (ξ)) := by
  rcases lt_or_ge p.root.column j with l | low
  · obtain ⟨m,im,y,g,_⟩ := h.parent l f
    have mj := (g.shape (Cut.l p)).2.1
    have le := OneY.Normalization.pull_mono p.root.column w.off im
    rw [pull_push] at le
    rcases le.eq_or_lt with eq|lt
    · refine ⟨by rw [eq]; exact g,?_⟩
      intro a b
      have e := eq.symm.trans (w.in_gap a b)
      rw [e,w.cut_coord] at y
      exact (branch y w.normal b).mp f
    have lt' : i < μ m := im.lt_of_ne (by
      intro eq
      exact lt.ne (by rw [eq,pull_push]))
    have pre := (branch y w.normal lt').mp f
    have d : p.root.column < m ∨ i < p.root.column := by
      unfold pull at lt
      split at lt <;> omega
    obtain ⟨p',x⟩ := h.back pre d
    exact ⟨(branch g (Cut.l p) lt).mpr p',x⟩
  have e := c.resolve_left (not_lt_of_ge low)
  have e' := ((f.shape w.normal).1.trans_lt e)
  rw [pull,pull,if_pos e',if_pos e]
  exact ⟨h.early low e f,fun r => (e.not_ge r).elim⟩
termination_by j

theorem Valid.base (h : w.Valid) :
    Bit G k (μ q) (μ i) (μ j) ↔ Bit F k q i j := by
  refine ⟨fun f => ?_,h.forward⟩
  have l := (f.shape w.normal).2.1
  have c : p.root.column < j ∨ μ i < p.root.column := by
    unfold push at *
    split_ifs at l ⊢ <;> omega
  simpa only [pull_push] using (h.back f c).1


theorem Valid.mid (h : w.Valid) (l : p.root.column < j)
    (a : p.root.column ≤ i) (b : i < ξ) :
    Bit G k q i (μ j) ↔ Bit G k q i (ξ) ∧ Bit F k (π₀ q) p.root.column j := by
  constructor
  · intro f
    obtain ⟨g,r⟩ := h.back f (.inl l)
    rw [w.in_gap a b] at g
    exact ⟨r a b,g⟩
  rintro ⟨f,g⟩
  suffices s : Bit G k q (ξ) (μ j) from (branch s w.normal b).mpr f
  have r := h.forward g
  rw [w.cut_coord] at r
  rcases lt_or_ge q p.root.column with lt|ge
  · have e : μ (π₀ q) = q := by rw [pull,if_pos lt,push,if_pos lt]
    rwa [e] at r
  rw [w.in_gap ge ((f.shape w.normal).1.trans_lt b),w.cut_coord] at r
  apply refine_bit r _ w.normal
  obtain ⟨x,y,z,t,rfl,_,cz,s,rfl,d⟩ := f
  exact ⟨x,x,z,t,rfl,rfl,cz,s,rfl,d.port,.inl rfl,d.full⟩

theorem Valid.extra (h : w.Valid) (l : p.root.column < j)
    (a : p.root.column ≤ q) (b : q < ξ) :
    Bit G k q (μ i) (μ j) ↔ Bit G k q q (ξ) ∧ Bit F k p.root.column i j := by
  constructor
  · intro f
    obtain ⟨_,_,_,_,g⟩ := h.parent l f
    have r := (h.back f (.inl l)).1
    rw [w.in_gap a b,pull_push] at r
    exact ⟨g a b,r⟩
  rintro ⟨f,g⟩
  have r := h.forward g
  rw [w.cut_coord] at r
  exact refine_bit r f w.normal

theorem Valid.slide (h : w.Valid) :
    (board (Cut.l p)).Slide (board w.normal) p.root.column w.off (front.length+1) :=
  OneY.Normalization.Table.slide_of_fields (fun _ => h.base)
    (fun _ => h.mid) (fun _ l _ => h.extra l)

end Packet

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Packet.Valid.slide
