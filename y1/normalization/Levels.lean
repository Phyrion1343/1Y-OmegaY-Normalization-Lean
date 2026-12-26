import FiniteRun

/-! # An absolute bound on the extraction level throughout a run -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C S F G X Y Z : Table} {r i j d a b m n x y t u v k q L e D K : Nat} {f g : Stretch} {T V W : Table} {H c : Nat}

def Limited (A : Table) (n : Nat) := ∀ ⦃k q i j⦄, A k q i j → k < n

namespace Limited
variable (h : Limited A n)
include h

theorem part (s : Same B A B.n) : Limited B n :=
  fun ⦃_ _ _ _⦄ b => h ((s (bound b)).mp b)

theorem trim (m : Nat) : Limited (A.take m) n := fun ⦃_ _ _ _⦄ b => h b.2

theorem back (e : Ins B A a d) : Limited B n := fun ⦃_ _ _ _⦄ b => h (e.rel.mpr b)

theorem inserted (e : Ins A B a d) (b : Limited (B.take (a+d)) n) : Limited B n := by
  intro k q i j v
  rcases Nat.lt_or_ge j (a+d) with y|y
  · exact b (show (B.take (a+d)) k q i j from ⟨y,v⟩)
  have w : push a d (j-d) = j := by rw [push_right _ (by omega : a ≤ j-d)];omega
  rw [← w] at v
  exact h (e.rel.mp (by rw [e.free.undo (root v),e.free.undo v];exact v :
    B k (push a d (pull a d q)) (push a d (pull a d i)) (push a d (j-d))))

theorem paste (v : Limited F n) (p : Paste A F W a) : Limited W n :=
  h.inserted p.ins (by rw [p.prefix];exact v)

theorem with_peak (p : Peak B x K q a) (w : B.n = x+1) (pre : Same B A x)
    (l : K < n) : Limited B n := by
  intro k r i j b
  have e := bound b
  rcases Nat.eq_or_lt_of_le (show j ≤ x by omega) with t|t
  · subst j;exact Nat.lt_of_le_of_lt (p.high b).1 l
  exact h ((pre t).mp b)

theorem prefix_slide (s : Slide A B a d x) (_l : a < x) (z : Limited (B.take (a+d+1)) n) :
    Limited (B.take (x+d)) n := by
  intro k q i j b
  obtain ⟨u,v⟩ := b
  rcases Nat.lt_or_ge (a+d) j with y|y
  · have e : push a d (j-d) = j := by rw [push_right _ (by omega : a ≤ j-d)];omega
    rw [← e] at v
    have t : (Stretch.shift a d).dn i < j-d :=
      Stretch.shift_thin (by omega : a < j-d) d (lt v)
    exact h (s.under v (by omega) t)
  exact z (show (B.take (a+d+1)) k q i j from ⟨Nat.lt_succ_of_le y,v⟩)

end Limited

theorem Slice.limit {p : Peak F x K r y} (s : Slice p X Z B a d)
    (o : Limited X n) (e : Same F X x) : Limited F n := by
  apply o.with_peak p s.left e
  by_cases h : y = a ∧ X K r a (a+d)
  · exact o h.2
  rcases s.hit (fun g v => h ⟨g,v⟩) with w|⟨_,_,w⟩ <;> exact o w

theorem Joint.level {p : Peak F x K r y} {b : Peak T (x+1) k q i}
    (z : Joint A T Z b a K r y) (h : Slice p T Z B a 1) : K = k := by
  rcases z with ⟨e,_⟩|⟨_,_,w,m,_⟩
  · exact (h.immediate b e).2.elim (fun g => g.1) (fun g => g.1)
  exact (Slice.lost b w m).1

theorem Division.limited (v : Division A B a H q x) (h : Limited A n) : Limited B n := by
  obtain ⟨S,i,j⟩ := v.skipped
  have l := v.left
  apply (h.back i).inserted j
  rw [show a+1+(x+1-a) = x+1+1 by omega]
  obtain ⟨Y,T,D,K,r,y,k,z,c,p,b,eq,_,s,u⟩ := v.data
  have limit : H < n := by
    obtain ⟨_,_,_,g,t,_⟩ := v.high.1
    have := h g;omega
  have early : Limited (B.take (a+1+1)) n := by
    intro k q i j v'
    obtain ⟨w,g⟩ := v'
    rcases Nat.lt_or_ge j (a+1) with w'|w'
    · exact h ((v.same w').mp g)
    have e : j = a+1 := by omega
    subst j
    have := lt g
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ this) with l'|l'
    · subst i;have := v.cap g;omega
    exact h ((v.same (Nat.lt_succ_self _)).mp ((v.earlier l').mp g))
  rw [eq]
  have pre : Same T (B.take (x+1)) (x+1) := by
    rw [← eq]
    exact ((take_same _ _).restrict (Nat.le_succ _)).trans (take_same _ _).symm
  exact (h.prefix_slide v.slide l early).with_peak b s.width pre
    (by rw [← u.level s];exact h p.bit.2)

theorem Rewrite.limited {protect : Bool} {u : Gate A} (v : Rewrite u protect B)
    (h : Limited A n) : Limited B n := by
  have x' : Limited u.X n := by rw [← u.source];exact h.trim _
  have f : ∀ p : Plan u, Limited p.F n := fun p => p.slice.limit x' p.same
  cases v with
  | independent _ i => exact h.back i
  | plain p _ i v => exact (h.back i).paste (f p) v
  | split p _ _ e _ v => exact ((e.checked u.valid).limited h).paste (f p) v
  | spaced p _ _ e _ _ a' v =>
    refine ((e.checked u.valid).limited h).paste (Limited.paste ?_ (f p) a') v
    intro k q i j b
    have w := bound b
    change j < u.a+1+1 at w
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with eq|eq
    · subst j;exact x' (twig.last.mp b).2.1
    exact x' ((twig.same eq).mp b)

theorem CoreStep.limited (v : CoreStep A B) (h : Limited A n) : Limited B n := by
  obtain ⟨_,_,w⟩ := v;exact w.limited h

end OneY.Normalization.Table
