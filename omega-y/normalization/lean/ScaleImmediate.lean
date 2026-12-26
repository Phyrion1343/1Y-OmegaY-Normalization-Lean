import ScaleClassify

/-!
Shape at the immediate successor of the lower image. The old-root alternative need not keep the old height.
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
variable {p : Peak A x K y}
structure Pattern (p : Peak A x K y) (u : Peak X (x+d) L z) (a : ℕ) : Prop where
  left : A.n = x+1
  right : X.n = x+d+1
  cut : a < x
  pre : Same X A (a+1)
  lowered : Slide p.down u.down a d (x+1)
  pos : z = push a d y ∨ (y = a ∧ z = a)
  join : y = a → z = a → u.down L a (a+d)

theorem round_start (v : K.Valid) (e : K ≠ .sky) (r : K.q = a)
    (b : K.deg = 0) (z : 0 < d) : Round (μ) K K := by
  cases K with
  | sky => exact (e rfl).elim
  | tip P i k =>
    simp only [Addr.q_tip,Addr.deg_tip] at b r
    subst i k
    have f := Round.gap (pushMono a d) (i:=a) (t:=a)
      (fun j l => by rw [push_left l]; exact l)
      (by rw [push_at];exact Nat.lt_add_of_pos_right z) v 0
    rwa [map_left v.1 v.2.1] at f

namespace Slice
theorem floor_miss (s : Slice p X D Y a d) (r : Round (μ) g K) :
    ¬ D g (μ y) (x+d) := by
  rw [← s.fx]
  intro b
  have t := s.floor.project (Nat.lt_succ_self _) p.left (.last s.ceil.strict _) r b
  exact lt_irrefl _ (p.edge_iff.mp t.2).2

theorem floor_low {v : Peak A x K a} (s : Slice v X D Y a d) :
    ¬ D (K.lip a) a (x+d) := by
  intro b
  rw [← s.fx] at b
  have o := Group.pushPull a d a
  rw [pull_gap le_rfl (Nat.le_add_right _ _)] at o
  obtain ⟨_,g,t,m⟩ := s.floor.back (Nat.lt_succ_self _) s.cut o b
  exact (Addr.old_below (valid v.bit) (valid t) v.root_le (Table.pos v.bit) (v.edge_iff.mp t).2).not_ge m

theorem usual (s : Slice p X D Y a d) (u : Peak X (x+d) L z) (e : u.down = D)
    (h : y = a → ¬ X (K.lip a) a (a+d)) :
    z = μ y ∧ (L = K.map (μ) ∨ (L = K ∧ K.q = a ∧ K.deg = 0 ∧ X K a (a+d))) := by
  rcases s.hit h with t|⟨r,b,link,t⟩
  · obtain ⟨v,c⟩ := u.lost t (by rw [e];exact s.floor_miss (.same s.ceil.strict (valid p.bit)))
    exact ⟨v.symm,.inl c.symm⟩
  have q := round_start (valid p.bit) (Table.pos p.bit) r b s.pos
  obtain ⟨v,c⟩ := u.lost t (by rw [e];exact s.floor_miss q)
  exact ⟨v.symm,.inr ⟨c.symm,r,b,link⟩⟩

theorem immediate (s : Slice p X D Y a d) (u : Peak X (x+d) L z) (e : u.down = D) :
    Pattern p u a ∧
    ((z = μ y ∧ (L = K.map (μ) ∨ (L = K ∧ K.q = a ∧ K.deg = 0 ∧ X K a (a+d)))) ∨
     (y = a ∧ z = a ∧ L = K.lip a ∧ X L a (a+d))) := by
  have w : Slide p.down u.down a d (x+1) := by rw [e];exact s.floor
  by_cases h : y = a ∧ X (K.lip a) a (a+d)
  · obtain ⟨rfl,b⟩ := h
    rcases s.cross_or_round b with ⟨t,_⟩|⟨g,v,r⟩
    · obtain ⟨rfl,rfl⟩ := u.lost t (by rw [e];exact s.floor_low)
      exact ⟨⟨s.left,s.width,s.cut,s.pre,w,.inr ⟨rfl,rfl⟩,
        fun _ _ => (u.down_same s.anchor).mpr b⟩,.inr ⟨rfl,rfl,rfl,b⟩⟩
    have j : y+d = z := (u.lost v (by rw [e,← push_at];exact s.floor_miss r)).1
    subst z
    exact (s.floor_low (e ▸ (u.left_iff (Nat.lt_add_of_pos_right s.pos)).mpr b)).elim
  have t := s.usual u e (fun q b => h ⟨q,b⟩)
  refine ⟨⟨s.left,s.width,s.cut,s.pre,w,.inl t.1,?_⟩,.inl t⟩
  intro q b
  have m := t.1
  rw [q,b,push_at] at m
  exact ((Nat.lt_add_of_pos_right s.pos).ne m).elim
end Slice

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.immediate
