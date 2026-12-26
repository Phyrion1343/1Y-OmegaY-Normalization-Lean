import Mixed

/-! # Preserving a cut across lowering, copying, and insertion -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {S T B : Table} {m d y x g L c r K : Nat} {f : Stretch}

/-- A cut beyond which no reference returns to (r,c), and references
to r have extraction level at most K. This is (12) in bit form. -/
structure Cap (S : Table) (r K c : Nat) : Prop where
  valid : r < c
  check : ∀ {k q i j}, c ≤ j → r ≤ i → i < c → S k q i j → i = r ∧ k ≤ K

namespace Cap
theorem root_side (h : Cap S r K c) (l : c ≤ x) (p : Peak S x L g y) :
    y ≤ r ∨ c ≤ y := by
  by_cases a : r ≤ y
  · rcases Nat.lt_or_ge y c with b|b
    · exact .inl (Nat.le_of_eq (h.check l a b p.bit).1)
    · exact .inr b
  · omega

theorem down (h : Cap S r K c) (u : c ≤ x) (p : Peak S x L g y) :
    Cap p.down r K c := by
  refine ⟨h.valid,?_⟩
  intro k q i j jc ri ic b
  have := bound b
  rw [p.down_n] at this
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ this) with e|e
  · subst j
    rcases Nat.lt_or_ge i y with l|l
    · exact h.check ((h.root_side u p).resolve_left (by omega)) ri ic ((p.left_iff l).mp b)
    · exact h.check u ri ic ((p.right_iff l).mp b).1
  · exact h.check jc ri ic ((p.down_same e).mp b)

theorem copied (h : Cap S r K c) (u : c ≤ x) (p : Peak S x L g y)
    (t : Same T p.down (x+1)) (z : Slide B T y (x-y) (x+d+1))
    (w : T.n = x+d+(x-y)+1) (v : c ≤ y → Cap B r K c) : Cap T r K c := by
  have a := h.down u p
  refine ⟨h.valid,?_⟩
  intro k q i j jc ri ic b
  rcases Nat.lt_or_ge j (x+1) with l|l
  · exact a.check jc ri ic ((t l).mp b)
  have h' := bound b
  have yx := p.left
  have ql := le b
  have yj : y < j-(x-y) := by omega
  have ji : j-(x-y) < x+d+1 := by omega
  rcases h.root_side u p with b'|b'
  · rw [show j = push y (x-y) (j-(x-y)) by rw [push_right _ (Nat.le_of_lt yj)];omega] at b
    have s := ((shift_middle z ji yj (Nat.le_trans b' ri)
      (by omega : i < y+(x-y))).mp b).1
    rw [Nat.add_sub_of_le (Nat.le_of_lt yx)] at s
    exact a.check u ri ic ((t (Nat.lt_succ_self _)).mp s)
  · have t' := shift_image (k:=k) (i:=i) (q:=q) z ji
    rw [push_left _ (by omega : i < y),push_left _ (by omega : q < y),
      push_right _ (Nat.le_of_lt yj),Nat.sub_add_cancel (by omega : x-y ≤ j)] at t'
    exact (v b').check (by omega) ri ic (t'.mp b)

theorem virt (h : Cap S r K c) (u : c ≤ x) {p : Peak S x L g y}
    (t : Virtual p T) : Cap T r K c :=
  h.copied (d:=0) u p t.start t.packed t.width (fun _ => h)

theorem inserted (h : Cap S r K c) (u : c ≤ m) (s : Ins S T m d)
    (privateCap : ∀ {k q i j}, m ≤ j → j < m+d → r ≤ i → i < c →
      T k q i j → i = r ∧ k ≤ K) : Cap T r K c := by
  refine ⟨h.valid,?_⟩
  intro k q i j jc ri ic b
  rcases Nat.lt_or_ge j m with l|l
  · exact h.check jc ri ic ((s.same l).mp b)
  rcases Nat.lt_or_ge j (m+d) with t|t
  · exact privateCap l t ri ic b
  have s' := s.width
  have := bound b
  have a := s.image (q:=q) (k:=k) (i:=i) (by omega : j-d < S.n)
  have := le b
  rw [push_left _ (by omega : i < m),push_left _ (by omega : q < m),
    push_right _ (by omega : m ≤ j-d),Nat.sub_add_cancel (by omega : d ≤ j)] at a
  exact h.check (by omega) ri ic (a.mp b)

theorem mapped (h : Cap S r K c) (s : Rebase S T f m) (l : f.Linear r) :
    Cap T (f r) K (f c) := by
  refine ⟨f.strict h.valid,?_⟩
  intro k q i j jc ri ic b
  have rj := Nat.le_trans (f.mono (Nat.le_of_lt h.valid)) jc
  have ei := (l.back ri).1
  have ej := (l.back rj).1
  rw [← ei,← ej] at b
  rw [← ei] at ri ic
  rw [← ej] at jc
  have b' := s.packed.under b (s.below (bound b))
    (by rw [f.project]; exact Nat.lt_of_not_ge (fun z => Nat.not_le.mpr (lt b) (f.mono z)))
  rw [f.project] at b'
  obtain ⟨e,t⟩ := h.check (f.reflects jc) (f.reflects ri)
    (Nat.lt_of_not_ge (fun z => Nat.not_le.mpr ic (f.mono z))) b'
  exact ⟨ei.symm.trans (congrArg _ e),t⟩

end Cap

end OneY.Normalization.Table
