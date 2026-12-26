import ScaleCancel

/-!
Rightmost strict differences lift to the group end, and are reflected there.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
abbrev Short (A : Table) (i : ℕ) (B : Table) (j t : ℕ) :=
  Earlier (col A i) (col B j) t
abbrev Match (A : Table) (i : ℕ) (B : Table) (j t : ℕ) :=
  Agree (col A i) (col B j) t

theorem Same.match_col (s : Same A B n) (l : i < n) (j : ℕ) :
    Match A i B i j := fun ⦃_ _⦄ _ => s l

theorem short_of_bit (e : Same A B x) (l : i < x) (v : B h i x) (z : ¬ A h i x)
    (b : ∀ t, i < t → t < x → ∀ g, A g t x ↔ B g t x) : Short A x B x x := by
  have no : ¬ Dom (col B x) (col A x) x := by
    intro t
    obtain ⟨k,g,ik,kx,u,r⟩ := t l v z
    exact r ((b k ik kx g).mp u)
  exact .of_not_ge (e.total.resolve_right no) no

theorem Span.agree_at (p : A.Span X f (x+1)) (q : B.Span Y f (x+1))
    (e : Same X Y (f x)) (l : i < x) (o : Group f i t)
    (v : ∀ g, A g i x ↔ B g i x) : X h t (f x) ↔ Y h t (f x) := by
  rw [p.member (Nat.lt_succ_self _) l o,q.member (Nat.lt_succ_self _) l o,
    Foot.same e (p.strict l)]
  exact and_congr_right fun _ => exists_congr fun g => and_congr_left' (v g)

theorem Span.match_map (p : A.Span X f (x+1)) (q : B.Span Y f (x+1))
    (e : Same X Y (f x)) (r : Single f x) (t : Match A x B x x) :
    Match X (f x) Y (f x) (f x) := by
  intro g i l
  obtain ⟨j,y,o⟩ := r l
  exact p.agree_at q e y o (fun _ => t y)

theorem Span.short_map (p : A.Span X f (x+1)) (q : B.Span Y f (x+1))
    (e : Same X Y (f x)) (r : Single f x) (t : Short A x B x x) :
    Short X (f x) Y (f x) (f x) := by
  obtain ⟨i,h,l,b,z,v⟩ := t.witness
  refine short_of_bit e (p.strict l) (q.carry (Nat.lt_succ_self _) b)
    (fun a => z (p.reflect (Nat.lt_succ_self _) a)) ?_
  intro k y u g
  obtain ⟨j,w,o⟩ := r u
  exact p.agree_at q e w o (v j (p.strict.lt_iff_lt.mp (y.trans_le o.cap)) w)

theorem Span.same_of (p : A.Span X f n) (q : B.Span Y f n)
    (e : Same X Y m) (z : ∀ i, i < n → f i < m) : Same A B n := by
  intro g i j l
  rw [← p.base l,← q.base l]
  exact e (z j l)

theorem Span.short_of (p : A.Span X f (x+1)) (q : B.Span Y f (x+1))
    (e : Same X Y (f x)) (r : Single f x) (t : Short X (f x) Y (f x) (f x)) :
    Same A B x ∧ Short A x B x x := by
  have z := (p.restrict (Nat.le_succ _)).same_of (q.restrict (Nat.le_succ _)) e
    (fun _ l => p.strict l)
  refine ⟨z,?_⟩
  rcases z.tri with s|s|s
  · exact s
  · exact (t.2 (p.match_map q e r s)).elim
  exact (t.not_ge (q.short_map p e.symm r s).1).elim

end Table

end OmegaY.Normalization.Scale
