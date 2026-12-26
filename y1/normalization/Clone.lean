import Pin
import OrderedSlide

/-! # Inserting a clone capped at an inherited row root -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B : Table} {r K R i k q x : Nat}

structure Clone (A B : Table) (r K R : Nat) : Prop where
  moved : Rebase A B (Stretch.shift r 1) (r+1)
  same : Same B A (r+1)
  link : B K R r (r+1)
  cap : ∀ {k q}, B k q r (r+1) → k < K ∨ k = K ∧ q ≤ R

namespace Clone

def extra (A : Table) (r K R : Nat) : Column := fun k q i =>
  A k q i r ∨ (i = r ∧ (k < K ∨ k = K ∧ q ≤ R) ∧ (q = r ∨ A k q q r))

theorem fits (A : Table) (r K R : Nat) : Fits A.bit (r+1) (extra A r K R) := by
  obtain ⟨m,t⟩ := A.finite
  have early : ∀ {k q i}, i < r → (extra A r K R k q i ↔ A k q i r) := by
    intro k q i l
    exact or_iff_left (fun p => Nat.ne_of_lt l p.1)
  refine ⟨?_,?_,?_,?_,?_,?_,m+K+1,?_⟩
  · rintro k q i (b|⟨e,l,h|h⟩)
    · exact ⟨le b,Nat.lt_succ_of_lt (lt b)⟩
    · omega
    · have := lt h; omega
  · rintro k q i (b|⟨e,l,h|h⟩) u
    · exact source b u
    · omega
    · rwa [e]
  · rintro k q g b (c|⟨e,_,_⟩) l
    · exact prior ((early (Nat.lt_trans l (lt c))).mp b) c l
    · rw [e];exact (early (by omega : q < r)).mp b
  · rintro k q i j (b|⟨e,_,_⟩) l
    · exact (early (Nat.lt_trans l (lt b))).trans (branch b l)
    · rw [e];exact early (by omega)
  · rintro k q g i (b|⟨e,l,h|h⟩) c
    · exact .inl (refine b c)
    · exact .inr ⟨e,by have := lt c;omega,.inr (by rwa [← h])⟩
    · exact .inr ⟨e,by have := lt c;omega,.inr (trans c (refine h c))⟩
  · rintro k L q i (b|⟨e,l,_⟩) u
    · exact .inl (layer b u)
    · exact .inr ⟨e,by omega,.inl e⟩
  · rintro k q i (b|⟨_,l,_⟩)
    · have := t b;omega
    · omega

theorem build (l : r < A.n) (v : R = r ∨ A K R R r) : ∃ B, Clone A B r K R := by
  let T := A.put (r+1) _ (fits A r K R)
  have pre : Same T A (r+1) := put_same _
  have last : ∀ {k q i}, T k q i (r+1) ↔ extra A r K R k q i := put_last _
  have p : Slide A T r 1 (r+1) :=
    initial_slide (pre.restrict (Nat.le_succ _)) (by
      intro k q i t
      exact last.trans (or_iff_left (fun e => Nat.ne_of_lt t e.1)))
  obtain ⟨B,h,s⟩ := Rebase.build
    (by change push r 1 (r+1) ≤ r+1+1;rw [push_right _ (Nat.le_succ _)];omega)
    p ((Stretch.linear_shift _ _).sub (Nat.le_succ _)) l
  have f : (Stretch.shift r 1).up (r+1) = r+1+1 := push_right _ (Nat.le_succ _)
  rw [f] at s
  have u := Nat.lt_succ_self (r+1)

  refine ⟨B,h,(s.restrict (Nat.le_succ _)).trans pre,
    (s u).mpr (last.mpr (.inr ⟨rfl,.inr ⟨rfl,Nat.le_refl _⟩,v⟩)),?_⟩
  intro k q z
  rcases last.mp ((s u).mp z) with a|⟨_,g,_⟩
  · exact False.elim (Nat.lt_irrefl _ (lt a))
  exact g

theorem width (h : Clone A B r K R) : B.n = A.n+1 :=
  h.moved.width.trans (push_right _ (Nat.le_of_lt h.moved.size))

theorem earlier (h : Clone A B r K R) (l : i < r) :
    B k q i (r+1) ↔ B k q i r := by
  have p := h.moved.packed
  by_cases e : q ≤ i
  · have v := shift_image (k:=k) (q:=q) (i:=i) p h.moved.size
    rw [push_base,push_left _ l,push_left _ (Nat.lt_of_le_of_lt e l)] at v
    exact v.trans (h.same (Nat.lt_succ_self _)).symm
  exact iff_of_false (fun v => e (le v)) (fun v => e (le v))

theorem initial_part (h : Clone A B r K R) (o : Ordered A) :
    Ordered (B.take (r+1+1)) := by
  let X := B.take (r+1+1)
  have s : Same X A (r+1) := ((take_same _ _).restrict (Nat.le_succ _)).trans h.same
  intro j t l k q i a b z
  have u := bound b
  rw [take_n] at u
  rcases Nat.lt_or_ge t (r+1) with c|c
  · exact ((o l).same s (by omega) c) a b z
  have e : t = r+1 := by omega
  subst t
  have z' : ∀ {k q i}, i < j → (X k q i (r+1) ↔ X k q i r) :=
    fun v => (take_same _ _ (Nat.lt_succ_self _)).trans
      ((h.earlier (by omega)).trans (take_same _ _ (by omega)).symm)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with f|f
  · subst j;exact False.elim (z ((z' a).mp b))
  obtain ⟨c,k',q',v,w,g,s'⟩ := ((o f).same s (by omega) (by omega)) a ((z' a).mp b) z
  exact ⟨_,_,_,v,w,g,fun b' => s' ((z' w).mp b')⟩

theorem ordered (h : Clone A B r K R) (o : Ordered A) : Ordered B :=
  o.slide h.moved.packed h.width (h.initial_part o) (take_same _ _).symm

end Clone

end OneY.Normalization.Table
