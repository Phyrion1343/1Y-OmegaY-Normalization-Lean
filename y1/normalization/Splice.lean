import Pressure
import PinMove

/-! # Changing one endpoint in a private interval -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S X C : Table} {r K c m d e x y k q i j : Nat}

/-- Outside the private interval two independent insertions of the
same width have exactly the same references. -/
theorem Ins.later (p : Ins S A m d) (t : Ins S B m d)
    (u : m+d ≤ j) (b : A k q i j) : B k q i j := by
  have v : push m d (j-d) = j := by rw [push_right _ (by omega : m ≤ j-d)];omega
  rw [← v] at b ⊢
  have e := p.free.undo b
  have s := p.free.undo (root b)
  rw [← e,← s,t.rel,← p.rel,e,s]
  exact b

namespace Scene
variable {P : Scene d e}

def useLeft (P : Scene d e) {C : Table} (l : Ins P.S C P.m d) : Scene d e :=
  ⟨P.S,C,P.B,P.a,l,P.right⟩

theorem replace_left (h : Same X P.S P.m) (w : X.n = P.m+d) :
    ∃ C, ∃ l : Ins P.S C P.m d, (P.useLeft l).lhs = X := by
  obtain ⟨C,t,s⟩ := Ins.build h (Nat.le_of_eq w.symm) P.size
  refine ⟨C,t,?_⟩
  exact take_eq s (P.useLeft t).wideL w

theorem Guard.private_cap (v : Guard P r K c) : ∃ b, b ≤ P.m+d ∧ Cap P.A r K b := by
  rcases Nat.eq_or_lt_of_le v.before with o|o
  · subst c
    have t := v.common
    refine ⟨_,Nat.le_refl _,v.lt.trans_le (Nat.le_add_right _ _),?_⟩
    intro k q i j u h w b
    rcases Nat.lt_or_ge i P.m with l|l
    · have z := le b
      have g := P.left.rel (j:=j-d) (k:=k) (q:=q) (i:=i)
      change P.A k (push P.m d q) (push P.m d i) (push P.m d (j-d)) ↔ _ at g
      rw [push_left _ l,push_left _ (by omega : q < P.m),push_right _ (by omega : P.m ≤ j-d),
        Nat.sub_add_cancel (by omega : d ≤ j)] at g
      exact t.check (by omega) h l (g.mp b)
    · exact False.elim (P.left.free l w u b)
  · exact ⟨c,by omega,(v.both o).1⟩

theorem Guard.isolated (v : Guard P r K c) (u : P.m ≤ y) (l : y < x)
    (w : P.lhs.n = x+1) : Isolated P.A x y K r := by
  rw [P.lenL] at w
  apply Isolated.make (Nat.lt_of_lt_of_le v.lt u) l
  · intro k q i j z t a
    unfold Scene.m at w u
    exact P.left.free (by omega) (by omega) (by omega)
  rw [← w]
  exact v.private_cap

theorem Guard.replace (v : Guard P r K c) (l : Ins P.S C P.m d)
    (a : c < P.m → Cap (P.useLeft l).lhs r K c) : Guard (P.useLeft l) r K c := by
  refine ⟨v.before,v.common,?_⟩
  intro t
  refine ⟨v.common.inserted v.before l ?_,(v.both t).2⟩
  intro k q i j mj jm ri ic b
  exact (a t).check (Nat.le_trans v.before mj) ri ic (take_bit.mpr ⟨jm,b⟩)

theorem Supports.replace_seam {u g L n : Nat}
    (h : Supports P P.lhs n) (l : Ins P.S C P.m d)
    (v : Peak P.rhs x L g u) (ax : P.a < x)
    (t : Same (P.useLeft l).lhs P.lhs (x+n))
    (w : (P.useLeft l).lhs.n = x+n+1)
    (z : Slide v.down (P.useLeft l).lhs P.a n (x+1)) :
    Supports (P.useLeft l) (P.useLeft l).lhs n := by
  rcases h with h|⟨K,r,c,m,s,u⟩
  · exact .inl (fun e => (t (by omega : P.a+n < x+n)).mpr (h e))
  refine .inr ⟨K,r,c,m.replace l ?_,?_,u⟩
  · intro r'
    obtain ⟨left,right⟩ := m.both r'
    have ca : c ≤ P.a := Nat.le_of_lt_succ r'
    have cap := right.prefix ((take_same P.B (P.m+e)).restrict (by rw [take_n];omega))
    have cr : Cap v.down r K c := cap.down (by omega) v
    refine ⟨m.common.valid,?_⟩
    intro k q i j cj ri ic p
    have a' := bound p
    rw [w] at a'
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a') with e'|e'
    · subst j
      have ql := le p
      have z' := shift_image (k:=k) (q:=q) (i:=i) z (Nat.lt_succ_self _)
      rw [push_right _ (Nat.le_of_lt ax),push_left _ (by omega : q < P.a),
        push_left _ (by omega : i < P.a)] at z'
      exact cr.check (by omega) ri ic (z'.mp p)
    · exact left.check cj ri ic ((t e').mp p).2
  · intro k q a'
    exact (s a').imp (t (by omega : P.a+n < x+n)).mpr (fun e => e)

variable {Q : Scene d e}
local notation "F" => Stretch.shift r 1

theorem Pinned.weaken {a s : Nat} (h : Pinned P Q r K)
    (v : Guard P r K c) (p : Peak P.lhs x K r a) (u : P.m ≤ a)
    (w : P.lhs.n = x+1) (l : Ins Q.S C Q.m d)
    (z : Same (Q.useLeft l).lhs Q.lhs ((F).up x))
    (t : Proxy p (Q.useLeft l).lhs (F).up s) :
    P.A.rho ≤ C.rho := by
  have endx : P.m+d = x+1 := P.lenL.symm.trans w
  have a' := h.early
  have end' : Q.m+d = (F).up x+1 := by
    rw [← h.maps.at_m]
    change push r 1 P.m+d = push r 1 x+1
    rw [push_right _ (Nat.le_of_lt a'),push_right _ (by have := p.left;omega : r ≤ x)]
    omega
  have z' : Same C Q.A ((F).up x) :=
    ((take_same C (Q.m+d)).symm.restrict (by omega)).trans
      (z.trans ((take_same Q.A _).restrict (by omega)))
  apply Weaker.le (f:=(F).up)
  have len : C.n = Q.A.n := l.width.trans Q.left.width.symm
  refine ⟨fun ⦃_ _⦄ a => (F).strict a,fun j => by rw [len];exact h.left.moved.inside j,?_⟩
  intro i j
  rcases Nat.lt_trichotomy i x with g|g|g
  · exact .inl (fun ⦃_ _ _⦄ e => (z' ((F).strict g)).mpr (h.left.moved.injects.apply e))
  · subst i
    have same : Same P.A P.lhs (x+1) := by
      rw [← endx];exact (take_same _ _).symm
    have same' : Same C (Q.useLeft l).lhs ((F).up x+1) := by
      rw [← end'];exact (take_same _ _).symm
    exact .inr ⟨_,_,_,_,_,v.isolated u p.left w,t.same same same'⟩
  · exact .inl fun ⦃_ _ _⦄ e =>
      Q.left.later l (by unfold Scene.m at end'; rw [end'];exact (F).strict g) (h.left.moved.injects.apply e)

end Scene

end OneY.Normalization.Table
