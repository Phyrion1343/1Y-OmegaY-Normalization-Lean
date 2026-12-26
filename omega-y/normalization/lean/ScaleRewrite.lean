import ScaleSpace

/-!
All local changes preserve order and rank, and strictly raise the lexicographic input.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A W : Table} {u : Gate A} {protect : Bool}
/-- A local rewrite at a failed comparison. The Boolean selects whether
to use the last-child safeguard. All constructors are expressed by
finite diagram operations. -/
inductive Rewrite (u : Gate A) (protect : Bool) (W : Table) : Prop
  | independent (z : ¬u.Active) (i : Ins W A u.a u.d)
  | plain {S : Table} (p : Plan u) (q : p.Plain p.cutAt)
      (i : Ins S A (u.a+1) (p.cutAt-(u.a+1))) (v : Paste S p.F W (u.a+1))
  | split {B : Table} {c j : Nat} {L : Addr} (p : Plan u) (h : p.Pick c L) (l : p.cutAt ≤ j) (e : SplitAt A B c L j)
      (skipChild : ¬(protect = true ∧ p.Space c)) (v : Paste B p.F W (c+1))
  | spaced {B F : Table} {c j : Nat} {L : Addr} (p : Plan u) (h : p.Pick c L) (l : p.cutAt ≤ j) (e : SplitAt A B c L j)
      (guarded : protect = true) (space : p.Space c) (a' : Extended u p.F F)
      (v : Paste B F W (c+1))

namespace Rewrite

theorem exists_for (u : Gate A) (protect : Bool) : ∃ W, Rewrite u protect W := by
  by_cases t : u.Active
  case neg =>
    obtain ⟨W,i,_⟩ := u.independent t
    exact ⟨W,.independent t i⟩
  obtain ⟨p⟩ := u.prepare t
  rcases p.pick with q|⟨c,L,h⟩
  · obtain ⟨_,W,i,v,_⟩ := p.plain_change q
    exact ⟨W,.plain p q i v⟩
  obtain ⟨j,B,l,e⟩ := h.build
  by_cases z : protect = true ∧ p.Space c
  · obtain ⟨_,W,a,v,_⟩ := z.2.change h l e
    exact ⟨W,.spaced p h l e.shape z.1 z.2 a v⟩
  obtain ⟨W,v,_⟩ := h.change l e
  exact ⟨W,.split p h l e.shape z v⟩

theorem correct (h : Rewrite u protect W) : Change A W u.x := by
  cases h with
  | independent z i =>
    obtain ⟨Y,a,o⟩ := u.independent z
    rwa [i.original a]
  | plain p q i v =>
    obtain ⟨_,Y,a,b,o⟩ := p.plain_change q
    have e := i.original a
    rw [e] at v
    rwa [v.unique b]
  | split p h l e _ v =>
    obtain ⟨Y,b,o⟩ := h.change l (e.checked u.valid)
    rwa [v.unique b]
  | spaced p h l e _ space a v =>
    obtain ⟨_,Y,t,b,o⟩ := space.change h l (e.checked u.valid)
    rw [Paste.unique a t] at v
    rwa [v.unique b]

end Rewrite

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Rewrite.exists_for
#print axioms OmegaY.Normalization.Scale.Table.Rewrite.correct
