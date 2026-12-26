import ScaleSplitTrack

/-!
In a split, reading an inserted column truncates the contraction at the repeated origin, with degree zero.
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
namespace Division
variable (v' : Division A B a H x)
include v'
local notation "μ" => push a 1
local notation "π" => pull a 1

theorem round_cases (s : a < j) (g : Loc B j k)
    (dropped : ¬Kept B p₀ i a) (eq : p₀ a = p₀ (a+1)) :
    (∃ S : Addr, S.Valid ∧ k = S.map (μ)) ∨
      (∃ P : Addr, Round (μ) k (P.tip a 0) ∧ P.tip a 0 ≤ H ∧
        ¬k.On (Kept B p₀ i) ∧
        collapse B p₀ i k = collapse B p₀ i ((P.tip a 0).map (μ))) := by
  have lo : ∀ r, r < a → μ r < a := fun r t => by rw [push_left t];exact t
  have val := g.valid
  induction k generalizing j with
  | sky => exact .inl ⟨.sky,trivial,rfl⟩
  | tip P q d ih =>
    rcases lt_trichotomy q a with u|rfl|u
    · exact .inl ⟨_,val,(map_left val u).symm⟩
    · have e : (P.tip q 0).Valid := ⟨val.1,val.2.1,Addr.permits_down val.2.2 (Nat.zero_le _)⟩
      have f := map_left (d:=1) val.1 val.2.1
      have t := Round.gap (pushMono q 1) lo (by rw [push_at];omega) e d
      rw [f] at t
      have b := v'.bound_at (g.source s)
      refine .inr ⟨_,t,(Addr.tip_mono P q (Nat.zero_le _)).trans b,fun y => dropped y.2,?_⟩
      rw [Addr.map_tip,f,collapse,collapse,if_neg dropped]
      simp only [push_at]
      split <;> simp [eq]
    · have l : q = μ (q-1) := by rw [push_right (show a ≤ q-1 by omega)];omega
      by_cases z : P = .sky
      · subst P
        exact .inl ⟨.tip .sky (q-1) d,⟨trivial,Nat.zero_le _,trivial⟩,by rw [Addr.map_tip,← l];rfl⟩
      have z' := g.prefix.resolve_left z
      rcases ih u (Loc.of_bit z') val.1 with ⟨Q,y,rfl⟩|⟨Q,r,w,e,h⟩
      · left
        have b : (Q.map (μ)).size ≤ μ (q-1) := by rw [← l];exact val.2.1
        exact ⟨Q.tip (q-1) d,⟨y,(Addr.size_map (pushMono _ _)).mp b,Addr.permits_map.mp val.2.2⟩,
          by rw [Addr.map_tip,← l]⟩
      exact .inr ⟨Q,r.further_gap (pushMono _ _) (fun j e => (lo j e).trans u) d,
        w,fun t => e t.1,by rw [collapse,if_neg e,h]⟩

theorem rounded_price (l : a ≤ i) (u : i < x) (v : Loc B (i+1) k)
    (r : Round (μ) k K) : price B (o ∘ π) (i+1) k = price A o i K ∧
      (k = K.map (μ) ∨ K.q = a ∧ K.deg = 0 ∧ K ≤ H) := by
  rw [← v'.exact_price l u]
  rcases v'.round_cases (Nat.lt_succ_of_le l) v (v'.lost_first (o:=o) l u.le)
    (by rw [Function.comp_apply,Function.comp_apply,pull_succ le_rfl,pull_pre le_rfl])
    with ⟨S,y,rfl⟩|⟨P,q,b,_,e⟩
  · rw [r.unique (Round.same (pushMono _ _) y)]
    exact ⟨rfl,.inl rfl⟩
  rw [r.unique q]
  exact ⟨by unfold price;rw [e],.inr ⟨rfl,rfl,b⟩⟩

end Division

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.rounded_price
