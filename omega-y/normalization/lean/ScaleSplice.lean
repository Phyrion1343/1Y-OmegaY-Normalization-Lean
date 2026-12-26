import ScaleSeamBound

/-!
Replacing one isolated endpoint in the private block. Later columns do not refer to its interior and the cut bounds persist.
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
/-- Outside the private interval two independent insertions of the
same width have exactly the same references. -/
theorem Ins.later (p : Ins S A m d) (t : Ins S B m d)
    (u : m+d ≤ j) (b : A g i j) : B g i j := by
  have v : push m d (j-d) = j := by rw [push_right (by omega : m ≤ j-d)];omega
  rw [← v] at b ⊢
  obtain ⟨_,_,rfl,rfl,z⟩ := p.old b
  exact t.rel.mpr z

namespace Scene
variable {P : Scene d e}

def useLeft (P : Scene d e) {C : Table} (l : Ins P.S C P.m d) : Scene d e :=
  ⟨P.S,C,P.B,P.a,l,P.right⟩

theorem replace_left (h : Same X P.S P.m) (w : X.n = P.m+d) :
    ∃ C, ∃ l : Ins P.S C P.m d, (P.useLeft l).lhs = X := by
  obtain ⟨C,t,s⟩ := Ins.build h (Nat.le_of_eq w.symm) P.size
  refine ⟨C,t,?_⟩
  exact take_eq s (P.useLeft t).wideL w

theorem Guard.private_cap (v : Guard P K c) : ∃ b, b ≤ P.m+d ∧ Cap P.A K.q K b := by
  rcases Nat.eq_or_lt_of_le v.before with o|o
  · subst c
    have t := v.common
    refine ⟨_,Nat.le_refl _,v.lt.trans_le (Nat.le_add_right _ _),?_⟩
    intro k i j u h w b
    rcases Nat.lt_or_ge i P.m with l|l
    · change P.a+1+d ≤ j at u
      have g := P.left.early_bit (t:=j-d) (k:=k) l
      rw [push_right (by omega : P.a+1 ≤ j-d),Nat.sub_add_cancel (by omega : d ≤ j)] at g
      exact t.check (by unfold Scene.m;omega) h l (g.mp b)
    · exact False.elim (P.left.free l w u b)
  · exact ⟨c,by omega,(v.both o).1⟩

theorem Guard.isolated (v : Guard P K c) (u : P.m ≤ y) (l : y < x)
    (w : P.lhs.n = x+1) : Isolated P.A x y K := by
  rw [P.lenL] at w
  apply Isolated.make (Nat.lt_of_lt_of_le v.lt u) l
  · intro k i j z t a
    unfold Scene.m at w u
    exact P.left.free (by omega) (by omega) (by omega)
  rw [← w]
  exact v.private_cap

theorem Guard.replace (v : Guard P K c) (l : Ins P.S C P.m d)
    (a : c < P.m → Cap (P.useLeft l).lhs K.q K c) : Guard (P.useLeft l) K c := by
  refine ⟨v.shape,v.pos,v.before,v.common,?_⟩
  intro t
  refine ⟨v.common.inserted v.before l ?_,(v.both t).2⟩
  intro k i j mj jm ri ic b
  exact (a t).check (Nat.le_trans v.before mj) ri ic (take_bit.mpr ⟨jm,b⟩)

theorem Supports.replace_seam {L : Addr}
    (h : Supports P P.lhs n) (l : Ins P.S C P.m d)
    (v : Peak P.rhs x L r) (ax : P.a < x)
    (t : Same (P.useLeft l).lhs P.lhs (x+n))
    (w : (P.useLeft l).lhs.n = x+n+1)
    (z : Slide v.down (P.useLeft l).lhs P.a n (x+1)) :
    Supports (P.useLeft l) (P.useLeft l).lhs n := by
  intro X f u c k i g o b s leq
  have guards : ∀ {K j}, Guard P K j → Clear X f K := by
    intro K j p
    apply c (p.replace l ?_)
    intro r'
    obtain ⟨left,right⟩ := p.both r'
    have ca : j ≤ P.a := Nat.le_of_lt_succ r'
    have cap := right.prefix ((take_same P.B (P.m+e)).restrict (by rw [take_n];omega))
    have cr := cap.down (by omega : j ≤ x) v
    refine ⟨p.common.valid,?_⟩
    intro k i y cj ri ic b
    have a' := bound b
    rw [w] at a'
    rcases (Nat.le_of_lt_succ a').eq_or_lt with e'|e'
    · subst y
      exact cr.check (by omega) ri ic ((z.late (Nat.lt_succ_self _) ax.le (ic.trans_le ca)).mp b)
    exact left.check cj ri ic ((t e').mp b).2
  obtain ⟨g',a',y'⟩ := h u guards o b s leq
  exact ⟨g',(t (by omega : P.a+n < x+n)).mpr a',y'⟩

variable {Q : Scene d e}
theorem Pinned.weaken {s : Addr} (h : Pinned P Q K.q K)
    (v : Guard P K c) (p : Peak P.lhs x K a) (u : P.m ≤ a)
    (w : P.lhs.n = x+1) (l : Ins Q.S C Q.m d)
    (z : Same (Q.useLeft l).lhs Q.lhs ((push K.q 1) x))
    (t : Proxy p (Q.useLeft l).lhs (push K.q 1) s) :
    P.A.rho ≤ C.rho := by
  have endx : P.m+d = x+1 := P.lenL.symm.trans w
  have a' := h.early
  have end' : Q.m+d = (push K.q 1) x+1 := by
    rw [← h.maps.at_m]
    rw [push_right (Nat.le_of_lt a'),push_right (by have := p.left;omega : K.q ≤ x)]
    omega
  have z' : Same C Q.A ((push K.q 1) x) :=
    ((take_same C (Q.m+d)).symm.restrict (by omega)).trans
      (z.trans ((take_same Q.A _).restrict (by omega)))
  apply Weaker.le (f:=(push K.q 1))
  have len : C.n = Q.A.n := l.width.trans Q.left.width.symm
  refine ⟨h.left.moved.mono,fun j => by rw [len];exact h.left.moved.inside j,?_⟩
  intro i j
  rcases Nat.lt_trichotomy i x with g|g|g
  · exact .inl (fun ⦃_ _⦄ e => (z' (h.left.moved.mono g)).mpr (h.left.moved.injects.apply e))
  · subst i
    have same : Same P.A P.lhs (x+1) := by
      rw [← endx];exact (take_same _ _).symm
    have same' : Same C (Q.useLeft l).lhs ((push K.q 1) x+1) := by
      rw [← end'];exact (take_same _ _).symm
    exact .inr ⟨_,_,_,_,v.isolated u p.left w,t.same same same'⟩
  · exact .inl fun ⦃_ _⦄ e =>
      Q.left.later l (by unfold Scene.m at end'; rw [end'];exact h.left.moved.mono g) (h.left.moved.injects.apply e)

end Scene

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Pinned.weaken
#print axioms OmegaY.Normalization.Scale.Table.Scene.Supports.replace_seam
