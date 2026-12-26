import ScaleReplaceSat

/-!
The remaining saturated case and the complete rank-preserving change without preliminary splitting.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
theorem Scene.erased_saturated {P : Scene n b} (u : Peak X (x+d) L z)
    {p : Peak F x K y} (h : Slice p X D Y a d)
    (power : Powered F X a d) (lo : Slice p u.down D Y a d)
    (ya : y = a) (deg : K.deg = 0) (link : X K a (a+d))
    (hit : X K (a+d) (x+d)) (miss : ¬ u.down K (a+d) (x+d))
    (risk : Risk P.B (x+d+1) K)
    (f : F = P.lhs) (s : X = P.rhs) (v : a = P.a) (o : Proper P)
    (t : Secured P.S X (a+1) a d) : P.A.rho = P.B.rho := by
  subst y;subst F;subst X;subst a
  obtain ⟨eq,eq'⟩ := u.lost hit miss
  subst z;subst L
  have w : P.a+1+b = x+d+1 := P.lenR.symm.trans h.width
  have high : High P K.q K :=
    (P.right.risk (Nat.lt_succ_of_le p.root_le)).mpr (by rwa [w])
  have low : Direct p P.rhs P.a d := by
    apply h.direct
    unfold Slice.Hit
    rw [push_at]
    rcases p.root_le.eq_or_lt with e|e
    · exact .inr ⟨e,deg,link,hit⟩
    left
    rw [map_left (valid p.bit) (by rw [Addr.size_eq (pos p.bit)];exact e)]
    exact hit
  symm
  rcases power with c|c
  · have a' : Proper P.swap := ⟨o.right,o.left⟩
    exact P.swap.saturated_equal (h.saturated lo u rfl link deg) c (a'.robust t) a' high low
  exact P.compare_eq fun v => c.stable v.left v.right v.lin v.same
    (v.refs (o.secure t)) ⟨K,link⟩ h.pre

namespace Plan
variable {g : Gate A} (p : Plan g)

theorem discarded (h : ¬p.Keep) (plain : p.Plain (g.last+1)) :
    ∃ S W, Ins S A (g.a+1) (g.last-g.a) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x := by
  by_cases j : p.Seam
  · have cap : p.Cap ∧ Risk A (g.last+1) p.K :=
      Classical.byContradiction fun e => h (.inr ⟨j,e⟩)
    obtain ⟨⟨⟨ya,deg,link⟩,_,hit,miss⟩,risk⟩ := cap
    refine erase_using p.slice g.valid g.source p.ordered p.same p.higher
      (p.secure plain (by have := g.cut;omega)) (p.free fun u => h (.inl u)) ?_
    intro P e f s v o t
    exact Scene.erased_saturated p.old p.slice p.powered (p.lower j).1
      ya deg link hit miss (by rw [e];exact risk) f s v o t
  exact p.discarded_exact (fun u => h (.inl u)) plain (Classical.byContradiction j)

theorem plain_change (h : p.Plain p.cutAt) :
    ∃ S W, Ins S A (g.a+1) (p.cutAt-(g.a+1)) ∧ Paste S p.F W (g.a+1) ∧ Change A W g.x := by
  by_cases l : p.Keep
  · have z : p.cutAt = p.b := if_pos l
    rw [z] at h ⊢
    exact p.retained l h
  have z : p.cutAt = g.last+1 := if_neg l
  rw [z] at h ⊢
  rw [Nat.add_sub_add_right]
  exact p.discarded l h

end Plan

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.erased_saturated
#print axioms OmegaY.Normalization.Scale.Table.Plan.plain_change
