import ScaleInside

/-!
Commuting a change of background past a shift of a later anchor. Availability at the new anchor uses the connection into it.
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
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
theorem Span.swap_head (r : Span A Y f (x+1))
    (p : Span A W (push (f a) d ∘ f) (x+1)) (same : Same Y W (f a+1))
    (s : Single f a) (l : a ≤ x) :
    Agree (col Y (f a)) (col W (f a+d)) (f a) := by
  intro g i b
  obtain ⟨j,v,o⟩ := s b
  have k := r.strict v
  have m : Group (push (f a) d ∘ f) j i := by
    have t := (Group.last (pushMono (f a) d) i).comp o (pushMono (f a) d)
    rwa [push_left b] at t
  have q := p.member (g:=g) (Nat.lt_succ_of_le l) v m
  simp only [Function.comp_apply,push_at,push_left k] at q
  unfold col
  rw [r.member (Nat.lt_succ_of_le l) v o,q,Foot.same same (Nat.lt_succ_of_lt k)]
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  apply and_congr_right
  intro e
  have z := (Addr.size_map r.strict).mpr ((size e).trans v)
  rw [← Addr.map_map,map_left ((Addr.map_valid r.strict).mpr (valid e)) z]

theorem Span.swap (r : Span A Y f (x+1))
    (p : Span A W (push (f a) d ∘ f) (x+1)) (same : Same Y W (f a+1))
    (s : Single f a) (l : a ≤ x) (lin : Linear f a)
    (link : Touch W (f a) (f a+d)) : Slide Y W (f a) d (f x+1) := by
  have h := r.swap_head p same s l
  have w : Return W (f a) (f a+d) := by
    unfold Return
    rw [same.symm.colEq (Nat.lt_succ_self _)]
    exact h
  exact r.cancel_tail p lin (linear_shift _ _) l ((w.anchor link).start.source same)

theorem slide_cancel (h : Slide A X a d (x+1)) (r : Slide A Y y e (x+1))
    (b : Slide X W y e (x+d+1)) (l : y < a) (t : a < x)
    (same : Same Y W (a+e+1)) (link : Touch X a (a+d)) :
    Slide Y W (a+e) d (x+e+1) := by
  have k := linear_shift y e
  have p := h.join b (by intro i j; unfold push; split <;> omega)
  rw [← (k.sub l.le).commute b.strict] at p
  have q := push_right (d:=e) l.le
  have v : Touch W (push y e a) (push y e a+d) := by
    obtain ⟨g,z⟩ := link
    rw [← k.add l.le d]
    exact ⟨_,b.carry (by omega : a+d < x+d+1) z⟩
  have u := r.swap p (by rw [q];exact same) (.push l e) t.le (k.sub l.le) v
  rwa [push_right (l.trans t).le,q] at u

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Span.swap
