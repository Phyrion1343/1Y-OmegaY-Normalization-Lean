import ScalePlain

/-!
One new copy of a root, with a prescribed positive address as the bound on the new edge.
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
variable {N M' : Addr}
structure Clone (A B : Table) (r : ℕ) (K : Addr) : Prop where
  moved : Rebase A B (push r 1) (r+1)
  same : Same B A (r+1)
  link : B K r (r+1)
  cap : ∀ {k}, B k r (r+1) → k ≤ K

namespace Clone

def extra (A : Table) (r : ℕ) (K : Addr) : Column := fun k i =>
  A k i r ∨ (i = r ∧ Loc A r k ∧ k ≤ K)

theorem early (v : i < r) : extra A r K g i ↔ A g i r :=
  or_iff_left (fun e => v.ne e.1)

theorem dom (l : i ≤ r) : Dom (extra A r K) (col A r) i :=
  fun ⦃_ _⦄ t v w => (w ((early (t.trans_le l)).mp v)).elim

theorem fits (v : Loc A r K) : Fits A (r+1) (extra A r K) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro k i (b|⟨rfl,l,_⟩)
    · exact ⟨loc b,Nat.lt_succ_of_lt (lt b)⟩
    exact ⟨l,Nat.lt_succ_self _⟩
  · rintro k i g t (b|⟨rfl,_,_⟩) l e
    · exact (early (l.trans (lt b))).trans (branch b l e)
    exact early l
  · rintro k i g (b|⟨rfl,_,m⟩) w e
    · exact .inl (lower b w e)
    exact .inr ⟨rfl,w,e.trans m⟩
  · refine ((A.fits r).finite.union (local_finite v)).subset ?_
    rintro k ⟨i,b|⟨_,l,m⟩⟩
    · exact .inl ⟨i,b⟩
    exact .inr ⟨l,m⟩
  rintro k i (b|⟨rfl,_,_⟩)
  · exact (dom (lt b).le).trans (order b)
  exact dom le_rfl

theorem build (l : r < A.n) (v : Loc A r K) : ∃ B, Clone A B r K := by
  let T := A.put (r+1) _ (fits v)
  have pre : Same T A (r+1) := put_same _
  have last : ∀ {k i}, T k i (r+1) ↔ extra A r K k i := put_last _
  have a : Anchor A T r 1 := by
    refine ⟨pre.symm.restrict (Nat.le_succ _),?_,?_⟩
    · intro k i e;exact (last.trans (early e)).symm
    intro i e h
    exact ⟨pre.colEq (Nat.lt_succ_self _),.inl ((Nat.le_of_lt_succ h.lt).antisymm e)⟩
  obtain ⟨B,h,s⟩ := Rebase.build
    (by change push r 1 (r+1) ≤ r+1+1;rw [push_right (Nat.le_succ _)])
    a.start ((linear_shift _ _).sub (Nat.le_succ _)) l
  rw [push_right (Nat.le_succ _)] at s
  have u := Nat.lt_succ_self (r+1)
  refine ⟨B,h,(s.restrict (Nat.le_succ _)).trans pre,
    (s u).mpr (last.mpr (.inr ⟨rfl,v,le_rfl⟩)),?_⟩
  intro k z
  rcases last.mp ((s u).mp z) with a|⟨_,_,g⟩
  · exact False.elim (Nat.lt_irrefl _ (lt a))
  exact g

theorem width (h : Clone A B r K) : B.n = A.n+1 :=
  h.moved.width.trans (push_right (Nat.le_of_lt h.moved.size))

theorem earlier (h : Clone A B r K) (l : i < r) :
    B g i (r+1) ↔ B g i r := by
  have t := Slide.early (h:=g) h.moved.packed h.moved.size l
  rw [push_at] at t
  exact t.trans (h.same (Nat.lt_succ_self _)).symm

theorem limit (h : Clone A B r K) (v : Loc A r g) (l : g ≤ K) : B g r (r+1) :=
  lower h.link ((h.same.loc (Nat.lt_succ_self _)).mpr v) l

theorem part (h : Clone A B r K) : Same B (A.put (r+1) _
    (fits ((h.same.loc (Nat.lt_succ_self _)).mp (loc h.link)))) (r+1+1) := by
  intro g i j l
  rcases (Nat.le_of_lt_succ l).eq_or_lt with e|e
  · subst j
    rw [put_last]
    rcases lt_or_ge i r with t|t
    · exact (h.earlier t).trans ((h.same (Nat.lt_succ_self _)).trans (early t).symm)
    constructor
    · intro z
      have := lt z
      obtain rfl : i = r := by omega
      exact .inr ⟨rfl,(h.same.loc (Nat.lt_succ_self _)).mp (loc z),h.cap z⟩
    rintro (v|⟨rfl,v,w⟩)
    · exact (t.not_gt (lt v)).elim
    exact h.limit v w
  exact (h.same e).trans (put_same _ e).symm

theorem ordered (h : Clone A B r K) (o : Ordered A) : Ordered B := by
  obtain ⟨x,w⟩ : ∃ x, A.n = x+1 := ⟨A.n-1,by have := h.moved.size;omega⟩
  have u := h.moved.packed
  rw [w] at u
  refine o.slide u (by have := h.moved.size;omega) (by rw [h.width,w])
    (o.put _ ?_) h.part.symm (put_same _)
  intro i l
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|s
  · exact dom le_rfl
  exact (dom s.le).trans (o s)

end Clone

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Clone.build
#print axioms OmegaY.Normalization.Scale.Table.Clone.ordered
