import ScaleCollapse

/-!
Contraction is monotone, stays in the bounded alphabet, and is strict below any level separating repeated origins.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
structure Chart (A : Table) (o : ℕ → ℕ) (n M : ℕ) : Prop where
  ord : Ordered A
  tags : Tagged A o n
  levels : Limited A M

theorem Rounded.up (h : Rounded A o i k R) : k ≤ R := by
  rcases h.shape with ⟨_,rfl⟩|⟨_,_,_,rfl,_,_,_,_,_,_,s⟩
  · exact le_rfl
  exact s.le

theorem Rounded.pos (h : Rounded A o i k R) (e : k ≠ .sky) : R ≠ .sky := by
  rcases h.shape with ⟨_,rfl⟩|⟨_,_,_,rfl,_⟩
  · exact e
  simp

theorem Rounded.le (h : Rounded A o i k R) (g : Rounded A o i K U) (m : k ≤ K)
    (u : Tagged A o n) (w : Ordered A) (y : Live A i) : R ≤ U := by
  rcases h.shape with ⟨_,rfl⟩|⟨P,q,r,rfl,a,b,_,e,_,f,_⟩
  · exact m.trans g.up
  exact le_of_not_gt (fun z => AddrFinal.gap g.valid g.support b.1 e
    (f.trans (m.trans g.up)) z h.valid w y u a)

theorem Tagged.collapse_le (v : Tagged A o n) (w : Ordered A) (l : Live A i)
    (h : Loc A i k) (g : Loc A i K) (e : k ≤ K) :
    collapse A o i k ≤ collapse A o i K := by
  obtain ⟨_,c⟩ := rounded_exists h o
  obtain ⟨_,d⟩ := rounded_exists g o
  rw [c.result,d.result]
  exact (v.increasing w l).le c.support d.support (c.le d e v w l)

theorem Tagged.pool (v : Tagged A o n) (w : Ordered A) (l : Live A i)
    (h : Loc A i k) (b : k.height ≤ M) :
    collapse A o i k ∈ Addr.pool n M := by
  obtain ⟨R,c⟩ := rounded_exists h o
  rw [c.result]
  refine ⟨(v.increasing w l).valid c.support c.valid,Addr.map_size.mpr (.inr ?_),?_⟩
  · exact (v ((c.support.last (c.pos h.pos)).1.live w l)).bound
  rw [Addr.height_map];exact c.height.trans b

structure Barrier (A : Table) (i : ℕ) (K : Addr) : Prop where
  loc : Loc A i K
  quiet : Static A i K
  rises : ∀ ⦃d J⦄, Mark A d i J → renew d i J < K
  avoids : ∀ ⦃d j J P⦄, Mark A d j J → Contains A j i →
    A (Addr.tip P d 0) d j → Addr.tip P d 0 < K → K < Addr.tip P j 0 → False

theorem Plan.Pick.barrier {w : Gate A} {plan : Plan w} (p : plan.Pick i K) : Barrier A i K :=
  ⟨p.location,p.static,fun ⦃_ _⦄ h => p.higher h,fun ⦃_ _ _ _⦄ h g b => p.avoids h b g⟩

theorem Mark.barrier (h : Mark A i j K) (v : Live A j) (w : Ordered A) : Barrier A i K := by
  refine ⟨loc h.label.bit,h.quiet,?_,?_⟩
  · intro d J m
    obtain ⟨_,b,t⟩ := (m.grows h.parent v).of_child w h.parent (.inl rfl)
    exact t.trans_le (h.label.high b)
  intro d y J P g e b s t
  have y' := (e.trans (.inr h.parent.path)).to_touch (e.le.trans_lt h.parent.path.lt)
  exact s.ne ((g.old b e.le y' h.label s.le t).1.symm)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Tagged.collapse_le
#print axioms OmegaY.Normalization.Scale.Table.Tagged.pool
