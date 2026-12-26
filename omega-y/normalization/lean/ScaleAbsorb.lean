import ScaleUniform

/-!
Dominating a private piece by a child of the remaining word.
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
theorem Peak.nested (p : Peak S x K y) (w : S.n = x+1) (a : Goes A S)
    (b : Goes B S) (l : A.n ≤ B.n) : Same A B A.n := by
  obtain ⟨i,C,t,u,c⟩ := p.at_end w a
  obtain ⟨j,D,r,v,e⟩ := p.at_end w b
  have ij : i ≤ j := Nat.le_of_not_lt (fun z => by have := border_strict p.left z; omega)
  rw [u]
  exact c.trans (((t.agree (r.lower _ ij) p.left).restrict (Nat.le_succ _)).trans
    (e.symm.restrict (by omega)))

theorem Peak.long_child (p : Peak S x K y) (w : S.n = x+1) (n : Nat) :
    ∃ D, Goes D S ∧ x < D.n ∧ n ≤ D.n ∧ Same D p.down (x+1) := by
  obtain ⟨D,v,l,Z,t,u⟩ := p.move w (n+1)
  have a := Nat.mul_le_mul_left (n+1) (by have := p.left; omega : 1 ≤ x-y)
  rw [Nat.mul_one] at a
  have b : x < border x y (n+1) := by unfold border; omega
  exact ⟨D,v,by omega,by unfold border at l; omega,(u.restrict b).trans t.start⟩

theorem Peak.later_touch (p : Peak S x K y) (w : S.n = x+1)
    (t : Touch p.down m x) (n : Nat) :
    ∃ D j, Goes D S ∧ n ≤ j ∧ Touch D m j := by
  obtain ⟨D,v,l,Z,r,u⟩ := p.move w (n+1)
  have a := Nat.mul_le_mul_left n (by have := p.left; omega : 1 ≤ x-y)
  rw [Nat.mul_one] at a
  exact ⟨D,border x y n,v,by unfold border; omega,
    (r.returns (Nat.le_succ n) t).change u (border_strict p.left (Nat.lt_succ_self n))⟩

/-- The segment before a returning column can absorb an independent
prefix which is uniformly bounded by that segment. -/
theorem Uniform.absorb (a : Ins S A m d) (t : Touch S m j)
    (z : Uniform (A.take (m+d)) (S.take j) m) : Uniform A S m := by
  have u := t.lt
  have w := t.bound
  let e := j-m
  have eq : m+e = j := by unfold e; omega
  obtain ⟨B,b,f⟩ := Ins.build (Same.refl S m) (d:=e) (by omega) (by omega)
  have h : Uniform A B m := Uniform.suffix a b (by
    rw [f.cuts (by rw [b.width]; omega) (by omega),eq]; exact z)
  exact h.trans (Uniform.duplicate b f (by rwa [eq])) (by rw [b.width]; omega)
    (b.pair a)

def Reserve (S A : Table) (m d : Nat) :=
  ∃ C, Goes C S ∧ Uniform (A.take (m+d)) C m

theorem Reserve.absorb (s : Reserve S A m d) (a : Ins S A m d)
    (p : Peak S x K y) (w : S.n = x+1) (t : Touch p.down m x)
    (i : Ins X Y m d) (v : Same Y A (m+d)) (r : Goes X S ∨ X = p.down) :
    ∃ D, Goes D S ∧ Uniform Y D m := by
  obtain ⟨C,c,u⟩ := s
  obtain ⟨D,j,b,l,z⟩ := p.later_touch w t (max C.n X.n)
  have h := t.lt
  have k := z.bound
  have w' := z.lt
  obtain ⟨mn,cs⟩ := c.start (by omega : m < S.n)
  have xs : Same X D X.n := by
    rcases r with r|r
    · exact p.nested w r b (by omega)
    · subst X
      obtain ⟨_,_,u,w',h⟩ := p.at_end w b
      exact (u.start.symm.restrict (by rw [p.down_n])).trans (h.symm.restrict (by omega))
  have cd := p.nested w c b (by omega)
  have sy : Same Y D m := i.same.trans (xs.restrict i.size)
  have yy : m+d ≤ Y.n := by rw [i.width]; have := i.size; omega
  obtain ⟨I,f,q⟩ := Ins.build sy yy (by omega : m ≤ D.n)
  have v' : Uniform Y I m :=
    Uniform.initial (i.middle f q.symm xs) (by rw [i.width,f.width]; omega) _
  have e : Uniform (I.take (m+d)) (D.take j) m := by
    rw [(q.trans v).cuts (by rw [f.width]; omega) (by rw [a.width]; omega)]
    apply u.trans _ mn
    · exact cs.trans (a.same.symm.trans ((take_same _ _).symm.restrict (by omega)))
    · exact Uniform.initial (cd.trans ((take_same _ _).symm.restrict (by omega)))
        (by rw [take_n]; omega) _
  exact ⟨D,b,v'.trans (Uniform.absorb f z e) (by rw [f.width]; omega)
    (q.restrict (by omega))⟩

theorem Reserve.change (s : Reserve S A m d) (a : Ins S A m d)
    (h : Rebase S T f m) (b : Rebase A B f m)
    (r : Same B T (f m)) (l : m < S.n) : Reserve T B (f m) d := by
  obtain ⟨C,c,u⟩ := s
  obtain ⟨mn,cs⟩ := c.start l
  obtain ⟨Z,z,q⟩ := h.change mn cs
  obtain ⟨D,v,g⟩ := h.reserve l c z q
  have k := b.keep_cut d (by rw [a.width];omega)
  exact ⟨D,v,(u.change k z).trans g z.before
    (q.trans (r.symm.trans ((take_same _ _).symm.restrict (by omega))))⟩

theorem Reserve.advance {V W : Table} (s : Reserve S A m d) (a : Ins S A m d)
    {p : Peak S x K y} (v : Virtual p V) (w : S.n = x+1)
    (b : Ins V W m d) (r : Same W A (m+d)) (l : m ≤ x) :
    Reserve V W m d := by
  obtain ⟨C,c,u⟩ := s
  have e : W.take (m+d) = A.take (m+d) :=
    r.cuts (by rw [b.width]; have := b.size; omega) (by rw [a.width]; omega)
  unfold Reserve
  rw [e]
  rcases v.all_steps w c with ce|c'
  · let F := push y (x-y)
    have t : x < F x := v.old_end
    have n : V.n = F x+1 := v.last
    obtain ⟨mn,cs⟩ := c.start (by omega : m < S.n)
    refine ⟨_,goes_take n,u.trans ?_ mn
      (cs.trans (a.same.symm.trans ((take_same _ _).symm.restrict (by omega))))⟩
    rw [ce]
    exact Uniform.initial (((take_same _ _).trans ((take_same _ _).symm.restrict
      (Nat.le_of_lt t))).restrict (Nat.min_le_left _ _)) (by rw [take_n,take_n]; omega) _
  · exact ⟨C,c',u⟩

theorem Virtual.anchored {V : Table} {p : Peak S x K y}
    (v : Virtual p V) (e : Touch p.down m x) (l : m ≤ y) :
    Touch v.peak.down m (push y (x-y) x) := by
  let F := push y (x-y)
  obtain ⟨k,t⟩ := e
  have h : Touch v.peak.down (F m) (F x) := touch ((v.lowered.base (Nat.lt_succ_self _)).mpr t)
  rcases Nat.eq_or_lt_of_le l with rfl|lt
  · have s : F m = x := v.first
    have h := Eq.mp (congrArg (fun i => Touch v.peak.down i (F x)) s) h
    exact ((touch ((v.start (Nat.lt_succ_self _)).mpr t)).change v.peak.down_same v.old_end).trans h
  · have s : F m = m := push_left lt
    rwa [s] at h

end Table

end OmegaY.Normalization.Scale
