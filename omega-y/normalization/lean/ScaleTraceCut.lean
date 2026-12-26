import ScaleRepeat

/-!
Trace a new address to the first inserted letter. The zero-degree companion of that letter is present in the same column, even if the address has a long tail.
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
theorem Loc.trace_new (v : Loc B j g) (m : StrictMono f) :
    (∃ h : Addr, h.Valid ∧ g = h.map f) ∨
    ∃ h u, Round f g h ∧ Loc B j u ∧ u ≤ g ∧ u.deg = 0 ∧ u.q ≤ g.q ∧
      Group f h.q u.q ∧ u.q < f h.q ∧ Round f u h := by
  induction g generalizing j with
  | sky => exact .inl ⟨.sky,trivial,rfl⟩
  | tip P i k ih =>
    have past : P = .sky ∨ B P P.q i := v.prefix
    have b₁ : P.size ≤ i := v.valid.2.1
    have b₂ : P.permits k := v.valid.2.2
    have ext : ∀ {u : Addr}, Loc B i u → u ≤ P.tip i k → Loc B j u := by
      intro u h l
      rcases (show i ≤ j from v.root).eq_or_lt with rfl|q
      · exact h
      exact h.move (v.source q) l
    have splitP : (∃ h : Addr, h.Valid ∧ P = h.map f) ∨
        ∃ h u, Round f P h ∧ Loc B i u ∧ u ≤ P ∧ u.deg = 0 ∧ u.q ≤ P.q ∧
          Group f h.q u.q ∧ u.q < f h.q ∧ Round f u h := by
      rcases past with rfl|s
      · exact .inl ⟨.sky,trivial,rfl⟩
      exact ih (Loc.of_bit s)
    rcases splitP with ⟨h,w,rfl⟩|⟨h,u,r,t,l,z,base,o,e,c⟩
    · obtain ⟨j₀,_,s⟩ := Table.select_group (m.id_le i)
      have a₁ := (Addr.size_map m).mp (b₁.trans s.cap)
      have a₂ := Addr.permits_map.mp b₂
      rcases s.cap.eq_or_lt with eq|r
      · exact .inl ⟨h.tip j₀ k,⟨w,a₁,a₂⟩,by rw [Addr.map_tip,← eq];rfl⟩
      have p : h.permits 0 := by
        by_cases hs : h = .sky
        · subst h; exact trivial
        exact (Addr.permits_iff hs).mpr (lt_of_le_of_lt (Nat.zero_le k) ((Addr.permits_iff hs).mp a₂))
      have R : (h.tip j₀ 0).Valid := ⟨w,a₁,p⟩
      have v₀ : Loc B i ((h.map f).tip i 0) :=
        ⟨⟨v.valid.1,b₁,Addr.permits_map.mpr p⟩,.inr ⟨_,_,rfl,past⟩⟩
      have l : (h.map f).tip i 0 ≤ (h.map f).tip i k := by
        rcases Nat.eq_zero_or_pos k with rfl|l
        · exact le_rfl
        exact (Addr.tip_right _ _ l).le
      exact .inr ⟨_,_,Round.gap m (fun _ b => s.low b) r R k,ext v₀ l,l,rfl,le_rfl,s,r,
        Round.gap m (fun _ b => s.low b) r R 0⟩
    have l' : u < P := l.lt_of_ne (by
      rintro rfl
      exact Addr.not_permits_of_zero z t.pos b₂)
    have ui : u.q < i := by
      rcases past with rfl|w
      · have eq := r.unique (Round.same m (show Addr.sky.Valid from trivial))
        subst h
        have q := c.least t.valid (Addr.lt_sky t.pos)
        exact (not_lt_of_ge (Table.map_up m u) q).elim
      exact base.trans_lt (Table.lt w)
    have new := c.new (by
      intro eq
      by_cases b : h = .sky
      · rw [b] at eq; exact t.pos eq
      exact e.ne (by rw [eq,Addr.q_map b]))
    have r' : Round f (P.tip i k) h := by
      cases h with
      | sky => exact (new.1 rfl).elim
      | tip Q j d =>
        obtain rfl : d = 0 := new.2
        exact r.further_gap m (fun _ y => (o.low y).trans ui) _
    have y := Addr.lt_tip t.valid ((Addr.size_eq t.pos).trans_le ui) l' k
    exact .inr ⟨h,u,r',ext t y.le,y.le,z,ui.le,o,e,c⟩

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Loc.trace_new
