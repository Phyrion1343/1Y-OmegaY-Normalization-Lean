import ScalePivot

/-!
A newly available position can only round to a degree-zero address based at the cut. It is witnessed by an incoming bit of the seam itself.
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
theorem Slide.inserted (s : Slide A X a d n) (j : i < n) (o : X.Ordered)
    (v : Same X A (a+1)) (l : a < n) (f' : Filled X a d)
    (g' : Loc X (μ i) g) (b : Round (μ) g K) (z : g ≠ K.map (μ)) :
    K.q = a ∧ X K a (a+d) := by
  have fixed : Anchor A X a d := Anchor.basic o v.symm (by
    intro g i t
    rw [← push_at]
    exact (s.early l t).symm)
  induction i using Nat.strongRecOn generalizing g with
  | ind i ih =>
    have real : ∀ {h}, X h h.q (μ i) → Round (μ) h K → h ≠ K.map (μ) →
        K.q = a ∧ X K a (a+d) := by
      intro h w r e
      rcases lt_or_ge i a with y|y
      · have hh := lt w
        rw [push_left y] at hh w
        have m := map_left (d:=d) (a:=a) (valid w) ((size w).trans (hh.trans y))
        have q := Round.same (pushMono a d) (valid w)
        rw [m] at q
        exact (e (by rw [r.unique q,m])).elim
      rcases y.eq_or_lt with rfl|t
      · rw [push_at] at w
        have u : a ≤ h.q := by
          by_contra! c
          have m := map_left (d:=d) (a:=a) (valid w) ((size w).trans c)
          have q := Round.same (pushMono a d) (valid w)
          rw [m] at q
          exact (e (by rw [r.unique q,m])).elim
        obtain ⟨P,s₀,y⟩ := fixed.above w u
        rw [r.unique y]
        obtain ⟨v',v₀,b'⟩ := f' u w
        exact ⟨rfl,lower v₀ ((v.loc (Nat.lt_succ_self _)).mpr s₀)
          ((y.iff_le s.strict (valid v₀)).mp b')⟩
      obtain ⟨j₀,j',c⟩ := Span.push_range t (lt w)
      exact ih j₀ j' (j'.trans j) (s.back j j' c w).1.arrive r e
    rcases g'.atCol with t|⟨P,k,rfl,u⟩
    · exact real t b z
    rcases u with rfl|u
    · have c := Round.same s.strict (Loc.head i k A).valid
      exact (z (by rw [b.unique c];rfl)).elim
    obtain ⟨h,t,r⟩ := s.round j (Loc.of_bit u)
    by_cases e : P = h.map (μ)
    · subst P
      have o := lt u
      rw [Addr.q_map t.pos] at o
      have v := Loc.after (t.source (s.strict.lt_iff_lt.mp o)) (Addr.permits_map.mp g'.valid.2.2)
      have c := Round.same s.strict v.valid
      exact (z (by rw [b.unique c];rfl)).elim
    have q := r.further s.strict e (s.strict.monotone t.root) k
    obtain rfl := b.unique q
    exact real u r e

theorem Slice.inserted (s : Slice p X D Y a d) (b : X g (μ y) (x+d))
    (r : Round (μ) g K) (z : g ≠ K.map (μ)) :
    K.q = a ∧ X K a (a+d) ∧ X K (μ y) (x+d) := by
  obtain ⟨k,q⟩ := s.slide.inserted p.left s.ordered s.pre s.cut s.filled (loc b) r z
  have v : Loc A y K := loc p.bit
  have v' : Loc X (μ y) K := by
    rcases (show a ≤ y by rw [← k];exact p.root_le).eq_or_lt with rfl|t
    · rw [push_at]
      exact dest q
    have u := v.source (k.trans_lt t)
    have b' := s.slide.carry p.left u
    rw [k,push_at] at b'
    exact dest (trans q b' (map_up s.ceil.strict _))
  exact ⟨k,q,Table.lower b v' ((r.iff_le s.ceil.strict (valid b)).mp (map_up s.ceil.strict _))⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slide.inserted
