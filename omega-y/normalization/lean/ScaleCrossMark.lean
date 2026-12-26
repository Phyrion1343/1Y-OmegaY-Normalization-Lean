import ScaleOldAtCut

/-!
Pulling an apparent old interval back to its old zero-degree endpoint.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1
namespace FixedMark
variable (w : FixedMark A B d i J a H x)
include w
theorem old_position (l : a < t) (u : t ≤ x) (v : Edge B j (t+1) k)
    (b : A (P.tip d 0) d i) (m : ¬Edge A d i (P.tip d 0) ∨ TallAt B j (P.tip d 0) (t+1))
    (e : i ≤ j) (s : P.tip d 0 ≤ k) (r : k < P.tip i 0) :
    ∃ p, i ≤ p ∧ Edge A p t (P.tip d 0) ∧
      (TallAt B j (P.tip d 0) (t+1) → TallAt A p (P.tip d 0) t) := by
  have z := w.lt_a
  have c := w.div
  have y := lower v.bit (w.parent.interval_loc c.valid ((c.same w.start).mpr b)
    e (loc v.bit) s r) s
  have n : ¬B (P.tip i 0) j (t+1) := fun h => r.not_ge (v.high h)
  rcases Nat.lt_trichotomy j a with g|g|g
  · have q := (c.prefix_bit (k:=P.tip d 0) l u g rfl).mp y
    refine ⟨j,e,w.prev.stuck w.ord e q (w.past l u) (fun h => n (c.prefix_send l u g h)),?_⟩
    intro f
    have p := f.earlier c.valid g (Nat.le_succ_of_le (Nat.le_of_lt l))
    exact (p.same c.same.symm (Nat.lt_succ_self _)).trans
      (.inr (c.high.1.earlier w.ord l u).path)
  · subst j
    obtain ⟨v,h⟩ := w.at_cut b l u y n m
    exact ⟨a,e,v,fun _ => h⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have l' : a ≤ j := by omega
  have p := map_left (d:=1) (valid b) (show (P.tip d 0).size ≤ a from z)
  refine ⟨j,Nat.le_trans w.left l',?_,fun f => c.sees_tall w.ord l' u (by rw [p];exact f)⟩
  have q := c.old_map (K:=P.tip d 0) l' u (by rw [p];exact y)
  refine w.prev.stuck w.ord (w.left.trans l') q (w.past l u) ?_
  intro h
  rcases l'.eq_or_lt with rfl|l'
  · exact n (w.at_new b u h)
  rcases c.preserve_bit l' u h with h|⟨_,_,h,_⟩
  · exact r.not_ge ((map_up (pushMono _ _) _).trans (v.high h))
  exact n h

theorem later (l : a < t) (u : t ≤ x) : TailSafe B d i J (t+1) := by
  have b := w.div
  have y := b.path l u
  have m := w.start
  have z := w.lt_a
  refine ⟨⟨?_,fun ⦃_⦄ => w.left_face l u,?_⟩,
    w.through_clone (.inr y) (Nat.succ_le_succ u)⟩
  · intro h;exact False.elim (h.last m y)
  intro P j k e a' h s r
  have f := (b.same w.start).mp e
  have q' := Addr.tip_left P w.first 0 0
  have g : ¬Edge B d i (P.tip d 0) → LastIn B i (t+1) ∧ Top B (t+1) (P.tip d 0) := by
    intro n
    have z' : ¬Edge A d i (P.tip d 0) := fun t' => n (t'.change b.same m)
    obtain ⟨p,p',q,_⟩ := w.old_position l u h f (.inl z') a' s r
    obtain ⟨v,j'⟩ := (w.prev.old f p' (w.past l u) q le_rfl q').2.1 z'
    exact ⟨w.early_last l u v,b.fixed_top l u z j'⟩
  refine ⟨?_,g,?_⟩
  · exact (s.eq_of_not_lt fun n => by
      obtain ⟨_,p⟩ := (g (w.parent.not_equal b.valid e a' (loc h.bit) n r)).2
      exact n.not_ge (p.high h.bit).1).symm
  intro p
  obtain ⟨_,p',q,v⟩ := w.old_position l u h f (.inr p) a' s r
  obtain ⟨f',j'⟩ := (w.prev.old f p' (w.past l u) q le_rfl q').2.2 (v p)
  exact ⟨fun h' => f' ((b.leaf w.ord (Nat.le_of_lt l) u).mp h'),b.fixed_top l u z j'⟩
end FixedMark

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.FixedMark.later
