import Packing

/-! # Composition and uniqueness of grouped extensions -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {A B C D : Table} {f g : Stretch} {k q i j m n v : Nat}

namespace Packed

theorem stop_comp (h : Packed B C g m) (l : f (f.dn (g.dn i)) < m)
    (a : Stop C g k q q) :
    Stop C (g.comp f) k q i ↔ Stop C g k q i ∧ Stop B f k (g.dn q) (g.dn i) := by
  let r := f (f.dn (g.dn i))
  change (i = g r ∨ C k q i (g r)) ↔ Stop C g k q i ∧
    (g.dn i = r ∨ B k (g.dn q) (g.dn i) r)
  rcases Nat.eq_or_lt_of_le (f.infl (g.dn i)) with e|e
  · change g.dn i = r at e
    rw [← e]
    simp only [true_or, and_true, Stop]
  · change g.dn i < r at e
    have t := g.before e
    rw [or_iff_right (Nat.ne_of_lt t),or_iff_right (Nat.ne_of_lt e),h l e]
    exact and_congr_left fun _ => and_iff_right a

theorem admit_comp (h : Packed B C g m) (l : f (f.dn (g.dn i)) < m)
    (s : f.dn (g.dn q) ≤ f.dn (g.dn i)) :
    Admit C (g.comp f) k q i ↔ Admit C g k q i ∧ Admit B f k (g.dn q) (g.dn i) := by
  have v := Nat.lt_of_le_of_lt (f.mono s) l
  constructor
  · intro a
    have z : Stop C g k q q := by
      rcases a.1 with t|t
      · have e : q = g (f (f.dn (g.dn q))) := t
        apply Or.inl
        exact e.trans (congrArg g ((g.project _).symm.trans (congrArg g.dn e.symm)))
      · exact h.root_stop (j:=f (f.dn (g.dn q))) t v
    have lq := (h.stop_comp v z).mp a.1
    have li := (h.stop_comp l z).mp a.2
    exact ⟨⟨lq.1,li.1⟩,lq.2,li.2⟩
  · rintro ⟨a,b⟩
    exact ⟨(h.stop_comp v a.1).mpr ⟨a.1,b.1⟩, (h.stop_comp l a.1).mpr ⟨a.2,b.2⟩⟩

theorem comp (h : Packed A B f n) (h' : Packed B C g m) (le' : ∀ j, j < n → f j < m) :
    Packed A C (g.comp f) n := by
  intro k q i j t l
  change f.dn (g.dn i) < j at l
  have s := le' _ t
  change C k q i (g (f j)) ↔ _ ∧ A k (f.dn (g.dn q)) (f.dn (g.dn i)) j
  rw [h' s (f.before l),h t l,← and_assoc]
  refine and_congr_left fun e => ?_
  exact (h'.admit_comp (Nat.lt_trans (f.strict l) s) (le e)).symm

theorem unique_at (h : Packed A B f n) (g : Packed A C f n)
    (ll : j < n) (p : Same B C (f j)) (l : f.dn i < j) :
    B k q i (f j) ↔ C k q i (f j) := by
  rw [h ll l,g ll l]
  refine and_congr_left fun e => ?_
  have w := f.strict l
  have t := Nat.lt_of_le_of_lt (f.mono (le e)) w
  simp only [Admit, Stop,p w,p t]

theorem same_finish (h : Packed A B f n) (g : Packed A C f n)
    (s : Same B C (f m)) (flat : ∀ j, m ≤ j → j < n → f j = f m+(j-m))
    (full : ∀ i, i < f m → f.dn i < m) (mn : m ≤ n) :
    Same B C (f m+(n-m)) := by
  induction mn with
  | refl => simpa using s
  | @step n l ih =>
    have e := flat n l (Nat.lt_succ_self _)
    have a := ih (h.restrict (Nat.le_succ _)) (g.restrict (Nat.le_succ _))
      (fun j u v => flat j u (Nat.lt_succ_of_lt v))
    have u : Same B C (f n) := by rw [e]; exact a
    intro k q i j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ f n by omega) with rfl|lt'
    · by_cases t : i < f n
      · apply h.unique_at g (Nat.lt_succ_self _) u
        by_cases v : i < f m
        · exact Nat.lt_of_lt_of_le (full i v) l
        have mn' : m ≤ n-1 := by omega
        have eq := flat (n-1) mn' (by omega)
        exact Nat.lt_of_le_of_lt (f.adj.mpr (by omega : i ≤ f (n-1))) (by omega)
      · exact iff_of_false (fun v => t (lt v)) (fun v => t (lt v))
    · exact u lt'

end Packed
end OneY.Normalization.Table
