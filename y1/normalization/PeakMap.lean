import Tiles

/-!
# Active bits under a grouped map

Conditions for decrement to commute with enlargement of the background.
They will hold in particular for a single virtual copy.
-/
namespace OneY.Normalization
set_option autoImplicit false
set_option maxHeartbeats 1700000

def Stretch.Thin (f : Stretch) (x : Nat) : Prop := ∀ ⦃i⦄, i < f x → f.dn i < x

theorem Stretch.shift_thin {y x : Nat} (l : y < x) (d : Nat) : (Stretch.shift y d).Thin x := by
  intro i h
  change i < push y d x at h
  change pull y d i < x
  rw [push_right _ (Nat.le_of_lt l)] at h
  unfold pull; split <;> omega

namespace Table
variable {A B : Table} {f : Stretch} {K g y x k q i j : Nat}

theorem Packed.peak (h : Packed A B f (x+1)) (end' : f.Thin x) (p : Peak A x K g y) :
    Peak B (f x) K (f g) (f y) := by
  refine ⟨(h.image (Nat.lt_succ_self _)).mpr p.bit,?_⟩
  intro k q i e
  have t := h.under e (Nat.lt_succ_self _) (end' (lt e))
  obtain ⟨l,u,s⟩ := p.high t
  refine ⟨l,fun a => f.adj.mp (u a),?_⟩
  intro a b
  subst q
  exact f.adj.mp (s a (f.project _))

theorem admit_same {m : Nat} (h : Same A B m) (a : f (f.dn i) < m)
    (b : f (f.dn q) < m) : Admit A f k q i ↔ Admit B f k q i := by
  simp only [Admit,Stop,h a,h b]

/-- A new bit inside the group of the root must already be present
after lowering. A new row immediately before the active row is excluded. -/
theorem Packed.down (h : Packed A B f (x+1)) (p : Peak A x K g y)
    (p' : Peak B (f x) K (f g) (f y))
    (gap : ∀ {k q i}, f.dn i = y → i < f y → B k q i (f y) → p.down k (f.dn q) y x)
    (row : ∀ {q}, f.dn q = g → Stop B f K q q → q = f g) :
    Packed p.down p'.down f (x+1) := by
  intro k q i j hj li
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|t
  case inr =>
    have r : Packed A B f x := h.restrict (Nat.le_succ _)
    exact (r.congr p.down_same.symm).same p'.down_same.symm (fun _ l => f.strict l) t li
  subst j
  have w := f.strict li
  have m : f.dn q ≤ f.dn i ∨ f.dn i < f.dn q := by omega
  rcases m with s|s
  case inr =>
    have e : i < q := Nat.lt_of_not_ge (fun g' => Nat.not_le.mpr s (f.dn_mono g'))
    exact iff_of_false (fun v => Nat.not_le.mpr e (le v)) (fun v => Nat.not_le.mpr s (le v.2))
  rw [admit_same p'.down_same w (Nat.lt_of_le_of_lt (f.mono s) w)]
  rcases Nat.lt_or_ge i (f y) with a|a
  · rw [p'.left_iff a]
    rcases Nat.eq_or_lt_of_le (f.adj.mpr (Nat.le_of_lt a)) with e|l
    · rw [e]
      constructor
      · intro b
        exact ⟨⟨h.root_stop (root b) (Nat.lt_succ_of_lt p.left),.inr (by rw [e]; exact b)⟩,
          gap e a b⟩
      · rintro ⟨⟨_,z⟩,_⟩
        unfold Stop at z; rw [e] at z
        exact z.resolve_left (Nat.ne_of_lt a)
    · rw [p.left_iff l,h (Nat.lt_succ_of_lt p.left) l]
  · have u : y ≤ f.dn i := f.reflects (Nat.le_trans a (f.infl _))
    rw [p'.right_iff a,p.right_iff u,h (Nat.lt_succ_self _) li,and_assoc]
    refine and_congr_right fun e => and_congr_right fun _ => not_congr ?_
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨f.project _,rfl,f.project _⟩
    · rintro ⟨z,rfl,b⟩
      exact ⟨Nat.le_antisymm (f.adj.mp (Nat.le_of_eq z)) a,rfl,row b e.1⟩

end Table
end OneY.Normalization
