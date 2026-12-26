import ScaleAnchorSwap

/-!
Pure address rounding for a shift. A threshold with a non-exact inverse must terminate at the cut, with exponent zero.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
theorem Round.shift (a d : ℕ) (v : g.Valid) :
    (∃ b : Addr, b.Valid ∧ g = b.map (push a d)) ∨
    (a < g.size ∧ ∃ P : Addr, Round (push a d) g (P.tip a 0)) := by
  induction g with
  | sky => exact .inl ⟨.sky,trivial,rfl⟩
  | tip P i k ih =>
    have l := v.2.1
    have q := Group.pushPull a d i
    rcases ih v.1 with ⟨b,w,rfl⟩|⟨y,b,r⟩
    · have s := (Addr.size_map (pushMono a d)).mp (l.trans q.cap)
      have t : b.permits k := Addr.permits_map.mp v.2.2
      rcases q.push_cases with eq|⟨e,u,z⟩
      · exact .inl ⟨b.tip (pull a d i) k,⟨w,s,t⟩,by rw [Addr.map_tip,← eq]⟩
      rw [e] at s
      have r : b.permits 0 := by
        by_cases v : b = .sky
        · subst b;exact trivial
        exact (Addr.permits_iff v).mpr (lt_of_le_of_lt (Nat.zero_le k) ((Addr.permits_iff v).mp t))
      exact .inr ⟨Nat.lt_succ_of_le u,b,Round.gap (pushMono a d)
        (fun j x => by rw [push_left x];exact x.trans_le u)
        (by rw [push_at];exact z) ⟨w,s,r⟩ k⟩
    have u := y.trans_le l
    exact .inr ⟨Nat.lt_succ_of_lt u,b,r.further_gap (pushMono a d)
      (fun j x => by rw [push_left x]; exact x.trans u) k⟩

theorem Round.at_cut (r : Round (μ) g h) (v : g.Valid) (m : g ≠ h.map (μ)) :
    h.q = a ∧ h.deg = 0 := by
  rcases Round.shift a d v with ⟨b,s,rfl⟩|⟨_,P,z⟩
  · exact (m (by rw [r.unique (.same (pushMono a d) s)])).elim
  rw [r.unique z]
  exact ⟨rfl,rfl⟩

namespace Table
theorem Slide.open_of_ne (s : Slide A B a d n) (l : i < n) (v : h.Valid)
    (e : h.q ≠ a) : OpenBelow A B (μ) i h := by
  intro g p z
  obtain ⟨u,t,b,r⟩ := (s.round l).iff_le s.strict p v z.le
  refine ⟨u,t,r.lt_of_ne ?_,b.cap⟩
  rintro rfl
  exact e (b.at_cut p.valid z.ne).1

theorem Slide.stop_of_ne (a d : ℕ) (e : i ≠ a) :
    StopBelow A B (push a d) i h := by
  intro g t o b
  rcases o.push_cases with v|v
  · exact ((lt b).ne v).elim
  exact (e v.1).elim

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Round.at_cut
