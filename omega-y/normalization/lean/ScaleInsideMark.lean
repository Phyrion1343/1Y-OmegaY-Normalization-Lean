import ScalePrevTall

/-!
Any actual edge in a transported marked gap has an exact preimage, including the prefix of its root address.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

end Table

namespace Addr
variable {h P K : Addr} {d b : ℕ} {f : ℕ → ℕ}

/-- Anything in the interval below P beginning with a fixed last letter
has P as an initial segment. In particular, P lies in the same range. -/
theorem q_lower (v : h.Valid) (l : P.tip d b ≤ h) (t : h < P) : d ≤ h.q := by
  have p : h ≠ .sky := fun e => ((e.symm.trans_lt t).not_ge (le_sky P))
  exact le_of_not_gt (fun z => l.not_gt (lt_tip v ((size_eq p).trans_le z) t b))

theorem has_ancestor (w : (P.tip d b).Valid) (v : (K.map f).Valid)
    (l : P.tip d b ≤ K.map f) (t : K.map f < P) : ∃ Q, P = Addr.map f Q := by
  induction K with
  | sky => exact (t.not_ge (le_sky _)).elim
  | tip K i z ih =>
    have q := q_lower v l t
    rw [map_tip,q_tip] at q
    rcases lt_trichotomy (K.map f) P with r|r|r
    · exact ih v.1 (l.trans (tip_lt _ _ _).le) r
    · exact ⟨K,r.symm⟩
    exact (t.asymm (lt_tip w.1 (w.2.1.trans q) r z)).elim
end Addr
namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1
namespace Division
variable (v' : Division A B a H x)
include v'
theorem old_rows (o : Ordered A) (l : a ≤ d) (b' : d < i) (w : i < x)
    (p : OldRows A d i) : OldRows B (d+1) (i+1) := by
  intro P j t k b u y e f g
  have l' := y.lt
  have z := lt e.bit
  have g' := v'.closed (by omega) (Nat.succ_le_succ w.le) y
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have tx : t ≤ x := by omega
  have path := (v'.route o (by omega) tx).mp y
  have r : a < j := by omega
  obtain ⟨K,m⟩ := ((v'.route o r.le tx).mp (touch e.bit)).edge
  rcases v'.edge_image r tx m with h|⟨h,_,m',_⟩
  case inr =>
    have c := congrArg Addr.q (e.unique m')
    exact False.elim ((Addr.q_lower (Table.valid e.bit) f (g.trans (Addr.tip_lt _ _ _))).not_gt
      ((c.trans h).trans_lt (Nat.lt_succ_of_le l)))
  obtain rfl := e.unique h
  obtain ⟨Q,rfl⟩ := Addr.has_ancestor (Table.valid b) (Table.valid e.bit) f
    (g.trans (Addr.tip_lt _ _ _))
  have il : a ≤ i := by omega
  have old : A (Q.tip d 0) d i := v'.slide.reflect w
    (by rw [push_right l,push_right il,Addr.map_tip,push_right l];exact b)
  rw [← push_right l,← Addr.map_tip] at f
  rw [← push_right il,← Addr.map_tip] at g
  have t' := p old (by omega) path m ((shiftMono _ _).le_iff_le.mp f) ((shiftMono _ _).lt_iff_lt.mp g)
  have eq := t'.1
  subst K
  refine ⟨by rw [Addr.map_tip,push_right l],?_,?_⟩
  · intro n
    obtain ⟨last,top⟩ := t'.2.1 fun f => n (by
      have v := (v'.slide.edge w).mpr f
      rwa [Addr.map_tip,push_right l,push_right il] at v)
    refine ⟨v'.ends o il (by omega) tx last,?_⟩
    rw [← push_right l,← Addr.map_tip]
    exact v'.root_above (by omega) tx rfl top e.bit
  intro v
  rw [← push_right l,← Addr.map_tip] at v ⊢
  obtain ⟨last,top⟩ := t'.2.2 (v'.sees_tall o r.le tx v)
  exact ⟨fun f => last ((v'.leaf o (by omega) tx).mp f),
    v'.root_above (by omega) tx rfl top e.bit⟩
end Division

end Table

end OmegaY.Normalization.Scale
