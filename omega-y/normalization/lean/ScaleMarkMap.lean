import ScaleProxy

/-!
A comparison with any number of marked isolated columns. A subsequent decrement at a marked column discharges its lower demands.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {A B V U T X F D S Y W : Table} {x y z u r i j k q c d e a m t n b : ℕ}
  {f g : ℕ → ℕ} {K L J D₀ M N H h : Addr}
local notation "α" => push y (x-y)
local notation "β" => push (f y) (f x-f y)
def Allowed (A B : Table) (f : Nat → Nat) (z : Nat) :=
  MapsAt A B f z ∨
  ∃ K u s, ∃ p : Peak A z K u, Isolated A z u K ∧ Proxy p B f s

/-- A strictly increasing comparison, allowing any number of isolated
columns with a lower demand at the rightmost maximum. -/
structure Weaker (A B : Table) (f : Nat → Nat) : Prop where
  inc : StrictMono f
  bound : ∀ {i}, i < A.n → f i < B.n
  atCol : ∀ {i}, i < A.n → Allowed A B f i

theorem Allowed.same (t : Allowed A B f z) (a : Same V A (z+1)) (b : Same U B (f z+1))
    (closed : ∀ {u K}, Isolated A z u K → Isolated V z u K)
    (map : ∀ i, i ≤ z → g i = f i) : Allowed V U g z := by
  rcases t with t|⟨K,u,s,p,l,t⟩
  · apply Or.inl
    apply MapsAt.change (f:=f) _ map
    intro k i v
    exact (b (Nat.lt_succ_self _)).mpr (t ((a (Nat.lt_succ_self _)).mp v))
  · exact .inr ⟨K,u,s,_,closed l,(t.same a b).change map⟩

theorem Allowed.normal (t : Allowed A B f z) (h : A h z x) :
    MapsAt A B f z := by
  rcases t with t|⟨_,_,_,p,l,_⟩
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
structure Ready (A B : Table) (f : Nat → Nat) (p : Peak A x K y)
    (a : Peak B (f x) J (f y)) : Prop where
  inc : StrictMono f
  old : ∀ {i}, i < x → Allowed A B f i
  top : Allowed A B f x
  seam : MapsAt p.down a.down f x

variable {p : Peak A x K y} {a : Peak B (f x) J (f y)}

theorem Ready.down (h : Ready A B f p a) : Weaker p.down a.down f := by
  refine ⟨h.inc,fun l => Nat.lt_succ_of_le (h.inc.monotone (Nat.le_of_lt_succ l)),?_⟩
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|e
  · subst i
    exact .inl h.seam
  · exact (h.old e).same (p.down_same.restrict e) (a.down_same.restrict (h.inc e))
      (fun v => v.down e p) (fun _ _ => rfl)

theorem Ready.dep (h : Ready A B f p a) (b : Parallel f g x y)
    (v : Virtual p V) (m : Virtual a U) (seam : MapsAt V U g x)
    (t : z ≤ x) (j : ℕ) (e : Touch A j z) : MapsAt V U g (α j) := by
  have l := e.lt.trans_le t
  clear t
  induction j using Nat.strongRecOn generalizing z with
  | ind j ih =>
    obtain ⟨k,c⟩ := e
    have old := (h.old l).normal c
    rcases lt_trichotomy j y with r|r|r
    · rw [push_left r]
      apply MapsAt.change (f:=f) _ (fun i v => b.old (v.trans l.le))
      have f' := h.inc l
      intro k u t
      exact (m.start (Nat.lt_succ_of_lt f')).mpr ((a.down_same f').mpr
        (old ((p.down_same l).mp ((v.start (Nat.lt_succ_of_lt l)).mp t))))
    · subst j
      rw [v.first]
      exact seam
    exact b.carry v.packed m.packed r l.le (fun i w => ih i w.lt w (w.lt.trans l)) old

theorem Ready.copied (h : Ready A B f p a) (b : Parallel f g x y)
    (w : A.n = x+1) (v : Virtual p V) (m : Virtual a U)
    (seam : MapsAt V U g x) (l : y < z) (t : z ≤ x) :
    Allowed V U g (α z) := by
  have r' : Allowed A B f z := by
    rcases t.eq_or_lt with e|e
    · exact e.symm ▸ h.top
    · exact h.old e
  have d := h.dep b v m seam t
  rcases r' with s|⟨K',u,s',p',iso,c⟩
  · exact .inl (b.carry v.packed m.packed l t d s)
  exact .inr ⟨_,_,_,_,iso.moved w t l v p',c.copy b v m.packed d t l iso⟩

theorem Ready.virt (h : Ready A B f p a) (w : A.n = x+1)
    (v : Virtual p V) (m : Virtual a U) : ∃ g, Weaker V U g := by
  obtain ⟨g,b⟩ := parallel_exists h.inc p.left
  have seam : MapsAt V U g x := by
    apply MapsAt.change (f:=f) _ (fun _ l => b.old l)
    intro k i r
    exact (m.start (Nat.lt_succ_self _)).mpr (h.seam ((v.start (Nat.lt_succ_self _)).mp r))
  refine ⟨g,b.dst,?_,?_⟩
  · intro i e
    rw [v.last] at e
    rw [m.last,← b.up]
    exact Nat.lt_succ_of_le (b.dst.monotone (Nat.le_of_lt_succ e))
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
      rw [push_right (Nat.le_of_lt t),Nat.sub_add_cancel (by omega : x-y ≤ i)] at z
      exact z

end Weaker

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Weaker.Ready.virt
