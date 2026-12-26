import ScaleSlice

/-!
The original root cut persists at every seam. All incoming bits in the gap lie below a transported cut bit.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
theorem Filled.same (h : Filled X a d) (s : Same Y X (a+d+1)) : Filled Y a d := by
  intro g i l v
  obtain ⟨u,t,b⟩ := h l ((s (Nat.lt_succ_self _)).mp v)
  exact ⟨u,(s (Nat.lt_succ_self _)).mpr t,b⟩

theorem Peak.roll (p : Peak G m K a) (l : a ≤ i) (z : p.down g i m) :
    p.down.Covered (push a (m-a)) a m g := by
  have e := (push_at a (m-a)).trans (Nat.add_sub_of_le p.left.le)
  have v : Group (push a (m-a)) a i := by
    have t := Group.pushPull a (m-a) i
    rw [pull_gap l ((lt z).le.trans_eq (Nat.add_sub_of_le p.left.le).symm)] at t
    exact t
  have q : StopBelow G p.down (push a (m-a)) a K :=
    Slide.below_of_early p.anchor.start (Nat.lt_succ_self _) (by
      rw [e]
      exact fun ⦃_ _⦄ r h => ((p.right_iff r).mp h).2)
  obtain ⟨u,h,b,t⟩ := q v (by rw [e];exact z)
  exact ⟨u,p.edge_iff.mpr ⟨h,b⟩,t⟩

theorem Tiles.seam' (h : Tiles A B a x n) (u : a < x)
    (l : b ≤ n) (z : i ≤ a) : B g i (border x a b) ↔ A g i x := by
  rcases z.eq_or_lt with rfl|t
  · induction b with
    | zero => simpa [border] using (h.start (h:=g) (i:=i) (Nat.lt_succ_self _))
    | succ b ih =>
      let d := (b+1)*(x-i)
      have e : i+d = border x i b := (border_succ u b).symm
      have q : i < i+d := e.symm ▸ u.trans_le (border_ge _ _ _)
      have s := h.block (b+1) l
      have v := ih (by omega)
      rw [← e] at v
      change B g i (x+d) ↔ _
      rw [← push_right u.le]
      refine ⟨fun y => v.mp (s.middle (Nat.lt_succ_self _) u le_rfl q y),fun y => ?_⟩
      have c := s.carry (Nat.lt_succ_self x) y
      rw [push_at] at c
      exact trans (v.mpr y) c (map_up s.strict g)
  exact (h.block _ l).late (Nat.lt_succ_self _) u.le t

theorem Tiles.seam (p : Peak A x K a) (h : Tiles p.down B a x n)
    (l : b ≤ n) (z : i ≤ a) : B g i (border x a b) ↔ p.down g i x :=
  h.seam' p.left l z

theorem Tiles.filled {p : Peak G m K a} (t : Tiles p.down Z a m n)
    (h : j ≤ n) (e : a+d = border m a j) : Filled Z a d := by
  intro g i l b
  rw [e] at b ⊢
  have u := p.left
  let f := push a (j*(m-a))
  have z : f m = border m a j := push_right u.le
  rw [← z] at b
  obtain ⟨r,c,q⟩ := Span.push_range (d:=j*(m-a)) u (lt b)
  obtain ⟨_,v,g',vb⟩ := (t.block j h).back (Nat.lt_succ_self _) c q b
  have w : a ≤ r := by
    by_contra! y
    exact y.not_ge (l.trans (q.cap.trans_eq (push_left y)))
  obtain ⟨k,hk,o⟩ := p.roll w g'
  refine ⟨k,(t.seam p h le_rfl).mpr hk,?_⟩
  have a' := vb.trans ((shiftMono a (j*(m-a))).monotone o)
  rw [Addr.map_map,shift_pair le_rfl (Nat.le_add_right _ _),
    show (m-a)+j*(m-a) = d by unfold border at e; omega] at a'
  exact a'

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Tiles.filled
