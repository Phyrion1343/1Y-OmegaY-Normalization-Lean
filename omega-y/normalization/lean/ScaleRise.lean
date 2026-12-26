import ScaleRegular

/-!
Increasing the final entry gives the next ordered column and a controller for the suffix.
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
def Comes (A B : Table) := A = B ∨ Desc A B

theorem Comes.refl (A : Table) : Comes A A := .inl rfl
theorem Comes.trans (u : Comes A B) (v : Comes B C) : Comes A C := by
  rcases u with rfl|u
  · exact v
  rcases v with rfl|v
  · exact .inr u
  exact .inr (Relation.TransGen.trans u v)

theorem Comes.le (u : Comes A B) : A.rho ≤ B.rho :=
  u.elim (fun e => (congrArg rho e).le) (fun l => (desc_lt l).le)

theorem Comes.take (A : Table) (m : ℕ) : Comes (A.take m) A :=
  (lt_or_ge m A.n).elim (fun l => .inr (desc_take l)) (fun l => .inl (take_long l))

theorem desc_last (o : A.Ordered) (w : A.n = x+1)
    (s : Same A B x) (l : Short A x B x x) (v : B.n = x+1) : Desc A B := by
  revert s l v
  apply B.last_induction x
  · intro C u _ z _
    obtain ⟨_,_,_,b,_⟩ := z.witness
    exact (u b).elim
  intro C g y p ih s l v
  have r := p.no_between s o l
  have b := s.trans p.down_same.symm
  by_cases q : Match A x p.down x x
  · rw [b.forced w p.down_n q]
    exact p.desc v
  exact Relation.TransGen.trans (ih b ⟨r,q⟩ p.down_n) (p.desc v)

theorem comes_last (o : A.Ordered) (w : A.n = x+1)
    (s : Same A B x) (l : Dom (col A x) (col B x) x) (v : B.n = x+1) : Comes A B := by
  by_cases t : Match A x B x x
  · exact .inl (s.forced w v t)
  exact .inr (desc_last o w s ⟨l,t⟩ v)

structure Rise (A G : Table) (m : ℕ) (P : Addr) (r : ℕ) : Prop where
  peak : Peak G m P r
  width : G.n = m+1
  ordered : Ordered G
  start : peak.down = A.take (m+1)

theorem Ordered.rise (o : Ordered A) (l : 0 < m) (b : m < A.n) :
    ∃ G P r, Rise A G m P r := by
  obtain ⟨s,u⟩ := (o.take (m+1)).represent
  have t : len s = m+1 := by rw [← code_n,← u,take_n,min_eq_left b]
  obtain ⟨k,r,y⟩ := snoc_split t l
  rw [y] at t u
  rw [snoc_len] at t
  obtain ⟨g,i,p,e⟩ := snoc_down r k
  generalize Expansion.Dynamics.take s m = a at *
  obtain rfl : m = len a := (Nat.succ.inj t).symm
  exact ⟨_,g,i,p,by simp,code_order _,e.trans u.symm⟩

namespace Rise
variable (rise : Rise A G m P r)
include rise

theorem same : Same rise.peak.down A (m+1) := by rw [rise.start];exact take_same _ _
theorem pre : Same G A m := rise.peak.down_same.symm.trans (rise.same.restrict (Nat.le_succ _))
theorem bound_col : m < A.n := by
  have t := rise.peak.down_n
  rw [rise.start,take_n] at t;omega

theorem higher : Short A m G m m := rise.same.short rise.peak.lt_down

theorem change (s : Same X A (m+1)) (w : m < X.n) : Rise X G m P r :=
  ⟨rise.peak,rise.width,rise.ordered,rise.start.trans (s.symm.cuts rise.bound_col w)⟩

theorem below (s : Same B A m) (z : Short A m B m m) (o : Ordered B) (t : B.n = m+1) :
    Comes G B := by
  have e := rise.pre.trans s.symm
  rcases e.tri with g|g|g
  · exact .inr (desc_last rise.ordered rise.width e g t)
  · exact .inl (e.forced rise.width t g)
  have b := rise.peak.no_between e.symm o g
  exact (z.not_ge (b.trans (rise.same.match_col (Nat.lt_succ_self _) _).dom)).elim

theorem unique (b : Rise A B m h a) : G = B :=
  rise.peak.no_merge b.peak rise.width b.width rise.ordered b.ordered (rise.start.trans b.start.symm)

end Rise

/-- Enough columns of the periodic stream to compare with the whole input. -/
theorem Rise.stream (h : Rise A G m P r) : ∃ Z, Ordered Z ∧ A.n ≤ Z.n ∧ Same Z A (m+1) ∧
    Slide Z Z r (m-r) (A.n+1) ∧ Desc Z G := by
  obtain ⟨Z,w,b,Y,t,s⟩ := h.peak.move h.width (A.n+2)
  have l := h.peak.left
  have z := t.period l (Nat.succ_pos 0) (Nat.le_refl (A.n+2))
  rw [Nat.one_mul] at z
  have u := Nat.le_mul_of_pos_right (A.n+1) (Nat.sub_pos_of_lt l)
  have len : A.n+(m-r)+1 ≤ border m r (A.n+2) := by
    unfold border; rw [Nat.succ_mul];omega
  have v : A.n+1 ≤ border m r (A.n+1)+1 := by unfold border;omega
  have b' := h.bound_col
  have e : A.n ≤ Z.n := by omega
  refine ⟨Z,w.ordered h.ordered,e,(s.restrict (by omega)).trans (t.start.trans h.same),?_,.single w⟩
  apply ((z.restrict v).source (s.restrict (by omega))).target s.symm
  intro i hi
  unfold push;split <;> omega


/-- The return based at r reaches m, with the first excess at t. -/
def Excess (A : Table) (r m t : Nat) :=
  ∃ d j, r+d = m ∧ j+d = t ∧ Over A r d j

theorem Excess.start (v : Excess A r m t) : m < t := by
  obtain ⟨_,_,rfl,rfl,h⟩ := v
  exact Nat.add_lt_add_right h.start _

theorem Excess.bound_end (v : Excess A r m t) : t < A.n := by
  obtain ⟨_,_,_,rfl,h⟩ := v;exact h.bound_end

theorem Excess.period (v : Excess A r m t) : Over A r (m-r) (t-(m-r)) := by
  obtain ⟨_,_,rfl,rfl,h⟩ := v
  simpa using h

theorem Excess.change (v : Excess A r m t) (s : Same B A (t+1)) : Excess B r m t := by
  obtain ⟨d,j,b,rfl,h⟩ := v
  exact ⟨d,j,b,rfl,h.change s⟩

end Table

end OmegaY.Normalization.Scale
