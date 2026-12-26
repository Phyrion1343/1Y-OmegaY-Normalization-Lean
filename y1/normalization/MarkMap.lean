import Proxy

/-! # Isolated-column comparisons are stable under virtual copying -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B U V : Table} {f g : Nat → Nat} {x y z K r s k q : Nat}

def Allowed (A B : Table) (f : Nat → Nat) (z : Nat) :=
  MapsAt A B f z ∨
  ∃ K r u s, ∃ p : Peak A z K r u, Isolated A z u K r ∧ Proxy p B f s

/-- A strictly increasing comparison, allowing any number of isolated
columns with a lower demand at the rightmost maximum. -/
structure Weaker (A B : Table) (f : Nat → Nat) : Prop where
  inc : Increasing f
  bound : ∀ {i}, i < A.n → f i < B.n
  atCol : ∀ {i}, i < A.n → Allowed A B f i

theorem MapsAt.change (t : MapsAt A B f z) (a : ∀ i, i ≤ z → g i = f i) :
    MapsAt A B g z := by
  intro k q i v
  have := le v
  have := lt v
  rw [a _ (Nat.le_refl _),a i (by omega),a q (by omega)]
  exact t v

theorem Allowed.same (t : Allowed A B f z) (a : Same V A (z+1)) (b : Same U B (f z+1))
    (closed : ∀ {u K r}, Isolated A z u K r → Isolated V z u K r)
    (map : ∀ i, i ≤ z → g i = f i) : Allowed V U g z := by
  rcases t with t|⟨K,r,u,s,p,l,t⟩
  · apply Or.inl
    apply MapsAt.change (f:=f) _ map
    intro k q i v
    exact (b (Nat.lt_succ_self _)).mpr (t ((a (Nat.lt_succ_self _)).mp v))
  · exact .inr ⟨K,r,u,s,_,closed l,(t.same a b).change map⟩

theorem Allowed.normal (t : Allowed A B f z) (h : A k q z x) :
    MapsAt A B f z := by
  rcases t with t|⟨_,_,_,_,p,l,_⟩
  · exact t
  have := l.avoid (lt h) h
  have := p.left
  omega

theorem Weaker.trim (t : Weaker A B f) (l : V.n ≤ A.n) (a : Same V A V.n)
    (b : Same U B U.n) (w : ∀ {i}, i < V.n → f i < U.n) : Weaker V U f :=
  ⟨t.inc,w,fun e => (t.atCol (Nat.lt_of_lt_of_le e l)).same (a.restrict e)
    (b.restrict (w e)) (fun v => v.trim a l) (fun _ _ => rfl)⟩

theorem Weaker.zero (t : Weaker A B f) (l : A.n = x+1) :
    Weaker (A.take x) (B.take (f x)) f := by
  have j : x < A.n := by omega
  apply t.trim (Nat.min_le_right _ _) ((take_same _ _).restrict (Nat.min_le_left _ _))
    ((take_same _ _).restrict (Nat.min_le_left _ _))
  intro i e
  rw [take_n,Nat.min_eq_left (Nat.le_of_lt (t.bound j))]
  exact t.inc (Nat.lt_of_lt_of_le e (Nat.min_le_left _ _))

namespace Weaker

/-- Information remaining after selection of the desired active row
on the right. Only the old columns before x and the seam are needed. -/
structure Ready (A B : Table) (f : Nat → Nat) (p : Peak A x K r y)
    (a : Peak B (f x) K s (f y)) : Prop where
  inc : Increasing f
  old : ∀ {i}, i < x → Allowed A B f i
  top : Allowed A B f x
  seam : MapsAt p.down a.down f x

variable {p : Peak A x K r y} {a : Peak B (f x) K s (f y)}

theorem Ready.down (h : Ready A B f p a) : Weaker p.down a.down f := by
  refine ⟨h.inc,fun l => Nat.lt_succ_of_le (h.inc.le (Nat.le_of_lt_succ l)),?_⟩
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|e
  · subst i
    exact .inl h.seam
  · exact (h.old e).same (p.down_same.restrict e) (a.down_same.restrict (h.inc e))
      (fun v => v.down e p) (fun _ _ => rfl)

theorem Ready.copied (h : Ready A B f p a) (b : Parallel f g x y)
    (w : A.n = x+1) (v : Virtual p V) (m : Virtual a U)
    (seam : MapsAt V U g x) (l : y < z) (t : z ≤ x) :
    Allowed V U g ((Stretch.shift y (x-y)).up z) := by
  have r' : Allowed A B f z := by
    rcases Nat.eq_or_lt_of_le t with e|e
    · exact e.symm ▸ h.top
    · exact h.old e
  rcases r' with d|⟨K',r',u,s',p',iso,c⟩
  · left
    intro k q i o
    have j := Stretch.shift_thin l (x-y) (lt o)
    exact b.bit seam v.packed m.packed l t o (d (v.packed.under o (Nat.lt_succ_of_le t) j))
  · exact .inr ⟨_,_,_,_,_,iso.moved w t l v,c.copy b v m.packed seam t l iso⟩

theorem Ready.virt (h : Ready A B f p a) (w : A.n = x+1)
    (v : Virtual p V) (m : Virtual a U) : ∃ g, Weaker V U g := by
  obtain ⟨g,b⟩ := parallel_exists h.inc p.left
  have seam : MapsAt V U g x := by
    apply b.old_map (Nat.le_refl _)
    intro k q i r
    exact (m.start (Nat.lt_succ_self _)).mpr (h.seam ((v.start (Nat.lt_succ_self _)).mp r))
  refine ⟨g,b.dst,?_,?_⟩
  · intro i e
    rw [v.last] at e
    rw [m.last,← b.up]
    exact Nat.lt_succ_of_le (b.dst.le (Nat.le_of_lt_succ e))
  · intro i e
    rcases Nat.lt_trichotomy i x with l|l|l
    · have f' := h.inc l
      exact (h.old l).same ((v.start.restrict (by omega)).trans (p.down_same.restrict l))
        ((m.start.restrict (by omega)).trans (a.down_same.restrict f'))
        (fun u => u.virt l v) (fun j hj => b.old (by omega))
    · subst i
      exact .inl seam
    · rw [v.width] at e
      have t : y < i-(x-y) := by omega
      have z := h.copied b w v m seam t (by omega)
      change Allowed V U g (push y (x-y) (i-(x-y))) at z
      rw [push_right _ (Nat.le_of_lt t),Nat.sub_add_cancel (by omega : x-y ≤ i)] at z
      exact z

end Weaker

end OneY.Normalization.Table
