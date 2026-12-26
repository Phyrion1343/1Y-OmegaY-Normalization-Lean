import ScaleMap

/-!
A ceiling certificate for a target threshold. Its least old upper
bound has degree zero whenever the target is strictly new.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


structure Round (f : ℕ → ℕ) (g h : Addr) : Prop where
  valid : h.Valid
  cap : g ≤ h.map f
  least : ∀ {b : Addr}, b.Valid → b < h → b.map f < g
  new : g ≠ h.map f → h ≠ .sky ∧ h.deg = 0

variable {h g P b c : Addr} {f s : ℕ → ℕ} {i j t a k d : ℕ}
namespace Round
theorem same (m : StrictMono f) (v : h.Valid) : Round f (h.map f) h where
  valid := v
  cap := le_rfl
  least := fun _ l => Addr.strict m l
  new := fun e => (e rfl).elim

theorem iff_le (s : Round f g h) (m : StrictMono f) (v : b.Valid) :
    g ≤ b.map f ↔ h ≤ b :=
  ⟨fun y => le_of_not_gt fun t => (s.least v t).not_ge y,
    fun y => s.cap.trans ((Addr.strict m).monotone y)⟩

theorem unique (s : Round f g h) (t : Round f g b) : h = b :=
  le_antisymm (le_of_not_gt fun z => (s.least t.valid z).not_ge t.cap)
    (le_of_not_gt fun z => (t.least s.valid z).not_ge s.cap)

theorem mono (s : Round f g h) (t : Round f c b) (l : g ≤ c) : h ≤ b :=
  le_of_not_gt fun z => (s.least t.valid z).not_ge (l.trans t.cap)

theorem comp (o : Round s c g) (r : Round f g h) (m : StrictMono f)
    (n : StrictMono s) : Round (s ∘ f) c h where
  valid := r.valid
  cap := by
    rw [← Addr.map_map]
    exact o.cap.trans ((Addr.strict n).monotone r.cap)
  least := by
    intro b v l
    rw [← Addr.map_map]
    exact o.least ((Addr.map_valid m).mpr v) (r.least v l)
  new := by
    intro ne
    rw [← Addr.map_map] at ne
    by_cases e : g = h.map f
    · subst g
      simpa only [ne_eq,Addr.map_eq_sky,Addr.deg_map] using o.new ne
    exact r.new e

/-- Cross the first skipped index. Later pairs cannot change this answer. -/
theorem gap (m : StrictMono f) (l : ∀ k, k < i → f k < t)
    (r : t < f i) (v : (P.tip i 0).Valid) (d : ℕ) :
    Round f ((P.map f).tip t d) (P.tip i 0) where
  valid := v
  cap := (Addr.tip_left _ r _ _).le
  least := by
    intro b w z
    obtain ⟨g,y,u,e,a⟩ := Addr.before_zero w v z
    have o : (g.map f).size ≤ t := by
      rw [Addr.map_size]
      by_cases q : g = .sky
      · exact .inl q
      exact .inr (l _ ((Addr.size_eq q).symm.trans_le u))
    exact ((Addr.strict m).monotone e).trans_lt
      (Addr.lt_tip ((Addr.map_valid m).mpr y) o (Addr.strict m a) d)
  new := fun _ => ⟨by simp,rfl⟩

theorem further (s : Round f g h) (m : StrictMono f)
    (ne : g ≠ h.map f) (l : f h.q ≤ t) (d : ℕ) :
    Round f (g.tip t d) h where
  valid := s.valid
  cap := ((Addr.tip_lt g t d).trans_le s.cap).le
  least := by
    intro b w z
    obtain ⟨p,y⟩ := s.new ne
    obtain ⟨a,v,k,u,e⟩ := Addr.before_degree_zero w s.valid y p z
    have o := ((Addr.size_map m).mpr k).trans l
    exact ((Addr.strict m).monotone u).trans_lt
      (Addr.lt_tip ((Addr.map_valid m).mpr v) o (s.least v e) d)
  new := fun _ => s.new ne

theorem further_gap (s : Round f g (P.tip i 0)) (m : StrictMono f)
    (l : ∀ k, k < i → f k < t) (d : ℕ) :
    Round f (g.tip t d) (P.tip i 0) where
  valid := s.valid
  cap := ((Addr.tip_lt g t d).trans_le s.cap).le
  least := by
    intro b w z
    obtain ⟨a,v,k,u,e⟩ := Addr.before_zero w s.valid z
    have o : (a.map f).size ≤ t := by
      rw [Addr.map_size]
      by_cases q : a = .sky
      · exact .inl q
      exact .inr (l _ ((Addr.size_eq q).symm.trans_le k))
    exact ((Addr.strict m).monotone u).trans_lt
      (Addr.lt_tip ((Addr.map_valid m).mpr v) o (s.least v (Addr.lt_tip v k e _)) d)
  new := fun _ => ⟨by simp,rfl⟩

end Round
open OneY.Normalization (push pull push_strict pull_push pull_mono)

theorem pushMono (a d : ℕ) : StrictMono (push a d) := fun _ _ => push_strict a d
theorem pullMono (a d : ℕ) : Monotone (pull a d) := fun _ _ => pull_mono a d
theorem pull_left (l : i < a) : pull a d i = i := if_pos l
theorem push_left (l : i < a) : push a d i = i := if_pos l
theorem push_right (l : a ≤ i) : push a d i = i+d := if_neg l.not_gt
theorem push_at (a d : ℕ) : push a d a = a+d := push_right le_rfl
theorem pull_gap (l : a ≤ i) (u : i ≤ a+d) : pull a d i = a := by
  rw [pull,if_neg l.not_gt]
  omega
theorem pull_right (l : a+d ≤ i) : pull a d i = i-d := by
  rw [pull,if_neg (by omega)]
  omega

theorem pull_le_iff : pull a d t ≤ i ↔ t ≤ push a d i := by
  unfold push pull
  split_ifs <;> omega

theorem map_left (v : h.Valid) (l : h.size ≤ a) : h.map (push a d) = h :=
  Addr.fixed v fun _ k => push_left (k.trans_le l)

theorem shiftMono (a d : ℕ) : StrictMono (Addr.map (push a d)) :=
  Addr.strict (pushMono a d)

theorem no_gap (a d i : ℕ) : push a d i < a ∨ a+d ≤ push a d i := by
  unfold push
  split <;> omega

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Round.gap
#print axioms OmegaY.Normalization.Scale.Round.further
