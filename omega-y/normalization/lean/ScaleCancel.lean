import ScaleVirtual

/-!
Cancellation for grouped maps, in full and at one additional column.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
namespace Span

theorem cancel_right (p : B.Span C s m) (v : A.Span C (s ∘ f) n)
    (l : ∀ i, i < n → f i < m) : A.Span B f n := by
  refine ⟨fun _ _ e => p.strict.lt_iff_lt.mp (v.strict e),?_,?_,?_⟩
  · intro h i j y a
    apply p.reflect (l j y)
    rw [Addr.map_map]
    exact v.carry y a
  · intro g i t j y ij o a
    obtain ⟨b,h,w,z⟩ := v.back y ij ((Group.last p.strict t).comp o p.strict)
      (p.carry (l j y) a)
    rw [← Addr.map_map] at z
    refine ⟨?_,h,w,(Addr.strict p.strict).le_iff_le.mp z⟩
    rcases b with ⟨k,u⟩|u
    · exact .inl ⟨p.strict.injective k,(p.loc_iff (l i (ij.trans y))).mp u⟩
    exact .inr (p.reflect (l i (ij.trans y)) u)
  intro i y g b
  obtain ⟨h,w,z⟩ := v.round y (p.loc_map (l i y) b)
  have d := Addr.strict p.strict
  refine ⟨h,w,z.valid,d.le_iff_le.mp ?_,?_,?_⟩
  · rw [Addr.map_map]; exact z.cap
  · intro a r e
    apply d.lt_iff_lt.mp
    rw [Addr.map_map]
    exact z.least r e
  intro ne
  apply z.new
  rw [← Addr.map_map]
  exact fun e => ne (d.injective e)

theorem cancel_point (p : A.Span B f (x+1)) (v : A.Span C (s ∘ f) (x+1))
    (b : B.Span C s (f x)) (y : Single f x) (z : Single s (f x)) :
    B.Span C s (f x+1) := by
  have w : ∀ {g t}, B g t (f x) → C (g.map s) (s t) (s (f x)) := by
    intro g t e
    obtain ⟨i,l,o⟩ := y (lt e)
    exact p.square b.strict (Nat.lt_succ_self _) l o e b.carries
      (fun a => by rw [Addr.map_map]; exact v.carry (Nat.lt_succ_self _) a)
  refine b.grow w ?_ (fun u => z u)
  intro g j t l c e
  obtain ⟨i,u,o⟩ := y l
  obtain ⟨_,h,a,d⟩ := v.back (Nat.lt_succ_self _) u (c.comp o b.strict) e
  rw [← Addr.map_map] at d
  exact b.parent_back w c e ⟨f i,c.cap.trans (b.strict.monotone o.cap),h.map f,
    p.carry (Nat.lt_succ_self _) a,d⟩

end Span

end Table

end OmegaY.Normalization.Scale
