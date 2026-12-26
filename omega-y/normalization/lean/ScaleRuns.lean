import ScaleTree

/-!
Independently removable runs of any finite length.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
theorem Free.common (h : Free A a d) (g : Free B a m)
    (s : Same B A (a+m)) (w : d ≤ m) : Free B a d := by
  intro k i j l v t b
  rcases Nat.lt_or_ge j (a+m) with u|u
  · exact h l v t ((s u).mp b)
  exact g l (by omega) u b
theorem Ins.ordered (v : Ins A B a d) (o : Ordered B) : Ordered A := by
  intro i j l u g x p q
  have r := o (v.slide.strict l) (v.slide.strict x) (v.rel.mpr p) (fun b => q (v.rel.mp b))
  obtain ⟨t,h,y,z,b,c⟩ := r
  obtain ⟨h',t',rfl,rfl,b'⟩ := v.old b
  exact ⟨_,_,v.slide.strict.lt_iff_lt.mp y,v.slide.strict.lt_iff_lt.mp z,b',fun s =>
    c (v.rel.mpr s)⟩

theorem Ins.backup (h : Ins F A a (m+d)) (g : Ins F C a d)
    (s : Same C F (a+d)) (l : Free A a m) (t : Slide F A a m (a+d)) :
    Ins C A a m := by
  have v := h.size
  obtain ⟨B,q⟩ := l.omit (by rw [h.width];omega)
  have c : Slide F B a d (F.n+1) :=
    cut_slide (Restricts.refl F) q.restricts (h.restricts (F.n+1))
      (fun _ t => t) (by
        intro i
        simp only [id_eq,push];split_ifs <;> omega)
  have u := t.same_of (q.restricts (a+d)) (Same.refl A (push a m (a+d)))
    (fun _ t => pushMono _ _ t)
  have b : Ins F B a d := by
    refine ⟨v,by have := h.width;have := q.width;omega,
      fun ⦃_ _ _⦄ k => c.base (Nat.lt_succ_of_lt k),?_⟩
    intro k i j y z w p
    have u := q.rel.mpr p
    rw [push_right y,push_right (by omega : a ≤ j)] at u
    exact h.free (by omega) (by omega) (by omega) u
  exact (g.unique b (s.trans u)).symm ▸ q


theorem Ins.many (h : Ins F A a (n*d)) (p : Peak F (a+d) K a)
    (w : F.n = a+d+1) (t : ∀ b, b < n → Slide F A a (b*d) (a+d))
    (free : ∀ b, b < n → Free A a (b*d)) : Uniform A F a := by
  induction n generalizing A with
  | zero =>
    rw [Nat.zero_mul] at h
    have eq := h.unique (Ins.id h.size) (by rw [Nat.add_zero];exact h.same)
    rw [eq];exact Uniform.refl _ _
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨C,g,s⟩ := Ins.build (Same.refl F a) (d:=d) (by omega) h.size
    have b := h.backup g s (free n (by omega)) (t n (by omega))
    obtain ⟨B,u,z⟩ := Ins.build h.same (d:=n*d) (by rw [h.width];omega) h.size
    have e := (g.at_root p w s).insert b u z.symm
    refine e.trans (ih u ?_ ?_) (by rw [u.width];omega) (z.restrict (by omega))
    · intro j v
      apply Span.target (t j (by omega)) z.symm
      intro i l
      have l' := Nat.mul_le_mul_right d v
      rw [Nat.succ_mul] at l'
      unfold push;split <;> omega
    · intro j v
      exact (free j (by omega)).common u.free z (Nat.mul_le_mul_right d (Nat.le_of_lt v))

end Table

end OmegaY.Normalization.Scale
