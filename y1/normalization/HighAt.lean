import Guard
import OrderedMove
import AlignPeak

/-! # High references and the exceptional loss of a witness -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B : Table} {r K j m i c x L g y d e : Nat}

/-- Column j reaches a column with a reference to r above the row
(K,r). This includes j itself. -/
def HighAt (A : Table) (r K j : Nat) :=
  ∃ b q, A (K+1) q r b ∧ (b = j ∨ Touch A b j)

namespace HighAt

theorem direct {q} (e : A (K+1) q r j) : HighAt A r K j := ⟨j,_,e,.inl rfl⟩

theorem bound (e : HighAt A r K j) : j < A.n := by
  obtain ⟨_,_,z,rfl|a⟩ := e
  · exact Table.bound z
  · exact a.bound

theorem above (e : HighAt A r K j) : r < j := by
  obtain ⟨_,_,z,rfl|a⟩ := e
  · exact Table.lt z
  · exact Nat.lt_trans (Table.lt z) a.lt

theorem trans (e : HighAt A r K i) (t : Touch A i j) : HighAt A r K j := by
  obtain ⟨b,_,z,rfl|a⟩ := e
  · exact ⟨b,_,z,.inr t⟩
  · exact ⟨b,_,z,.inr (a.trans t)⟩

theorem same (e : HighAt A r K j) (s : Same B A m) (l : j < m) : HighAt B r K j := by
  obtain ⟨b,_,z,rfl|a⟩ := e
  · exact direct ((s l).mpr z)
  · exact ⟨b,_,(s (Nat.lt_trans a.lt l)).mpr z,.inr (a.change s l)⟩

theorem map {f : Nat → Nat} (e : HighAt A r K j) (h : Injects A B f) :
    HighAt B (f r) K (f j) := by
  obtain ⟨b,_,z,rfl|a⟩ := e
  · exact direct (h.apply z)
  · exact ⟨_,_,h.apply z,.inr (a.map h)⟩

/-- The columns with a high reference form an initial segment after r. -/
theorem earlier (e : HighAt A r K j) (h : Ordered A) (r' : r < i) (l : i ≤ j) :
    HighAt A r K i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|g
    · exact e
    obtain ⟨b,q₀,z,w⟩ := e
    rcases Nat.lt_trichotomy b i with t|t|t
    · have u := Table.lt z
      obtain ⟨k,q,v⟩ := w.resolve_left (by omega)
      by_cases m : A k q b i
      · exact (direct z).trans (touch m)
      obtain ⟨c,_,_,bc,ci,a,_⟩ := h g t v m
      exact (ih c ci (Nat.lt_trans u bc) (by omega)).trans (touch a)
    · rw [← t]
      exact direct z
    · by_cases m : A (K+1) q₀ r i
      · exact direct m
      obtain ⟨c,_,_,rc,ci,a,_⟩ := h t r' z m
      exact (ih c ci rc (by omega)).trans (touch a)

theorem down (e : HighAt A r K j) (p : Peak A x L g y)
    (l : j ≤ x) (except : ¬(y = r ∧ L = K+1)) :
    HighAt p.down r K j := by
  rcases Nat.eq_or_lt_of_le l with o|o
  case inr => exact e.same p.down_same o
  subst j
  obtain ⟨b,_,z,rfl|a⟩ := e
  · exact direct (p.persist z (fun ⟨a,w,_⟩ => except ⟨a.symm,w.symm⟩))
  by_cases t : b = y
  · subst b
    exact direct ((p.left_iff (Table.lt z)).mpr z)
  exact ⟨b,_,(p.down_same a.lt).mpr z,.inr (p.survives a t)⟩

end HighAt

theorem cap_high (l : r < c) (left : ∀ i, r < i → i < c → HighAt A r K i)
    (right : ∀ j, c ≤ j → ¬HighAt A r K j) : Cap A r K c := by
  refine ⟨l,?_⟩
  intro k q i j cj ri ic b
  rcases Nat.eq_or_lt_of_le ri with e|e
  · subst i
    refine ⟨rfl,Nat.le_of_not_lt ?_⟩
    intro z
    rcases Nat.eq_or_lt_of_le z with s|s
    · apply right j cj
      rw [← s] at b
      exact HighAt.direct b
    · exact right j cj (HighAt.direct (layer b s))
  exact False.elim (right j cj ((left i e ic).trans (touch b)))

namespace Scene
variable {P Q : Scene d e} {f : Stretch}

def High (P : Scene d e) (r K : Nat) := ∃ j, P.m ≤ j ∧ HighAt P.S r K j

theorem High.live (h : High P r K) : P.m < P.S.n := by
  obtain ⟨_,l,w⟩ := h
  exact Nat.lt_of_le_of_lt l w.bound

theorem Proper.cut (h : Proper P) (a : r < P.m) (u : ¬ High P r K) :
    ∃ c, Guard P r K c := by
  classical
  let T := fun i => r < i ∧ ¬ HighAt P.S r K i
  have t : T P.m := ⟨a,fun z => u ⟨_,Nat.le_refl _,z⟩⟩
  have ex : ∃ i, T i := ⟨P.m,t⟩
  let c := Nat.find ex
  have w : T c := Nat.find_spec ex
  have l : c ≤ P.m := Nat.find_min' ex t
  have first : ∀ i, r < i → i < c → HighAt P.S r K i := by
    intro i r' j
    exact Classical.byContradiction fun n => Nat.find_min ex j ⟨r',n⟩
  have no : ∀ j, c ≤ j → ¬HighAt P.S r K j :=
    fun _ l b => w.2 (b.earlier h.core w.1 l)
  refine ⟨c,l,cap_high w.1 first no,?_⟩
  intro z
  constructor
  · exact cap_high w.1 (fun i j k => (first i j k).same P.left.same (Nat.lt_trans k z))
      (fun _ e b => w.2 ((b.earlier h.left w.1 e).same P.left.same.symm z))
  · exact cap_high w.1 (fun i j k => (first i j k).same P.right.same (Nat.lt_trans k z))
      (fun _ e b => w.2 ((b.earlier h.right w.1 e).same P.right.same.symm z))

theorem High.rebase (h : High P r K) (s : Rebase P.S Q.S f P.m)
    (e : f P.m = Q.m) : High Q (f r) K := by
  obtain ⟨j,l,v⟩ := h
  exact ⟨_,by rw [← e];exact f.mono l,v.map s.injects⟩

theorem High.decrement (h : High P r K) (w : P.S.n = x+1)
    (p : Peak P.S x L g y) (e : P.m = Q.m) (s : Same Q.S p.down (x+1))
    (except : ¬ (y = r ∧ L = K+1)) :
    High Q r K := by
  obtain ⟨j,l,v⟩ := h
  have h' := v.bound
  rw [w] at h'
  exact ⟨j,by rwa [← e],(v.down p (Nat.le_of_lt_succ h') except).same s h'⟩

theorem High.pop (h : High P r K) (w : P.S.n = x+1) (b : Blank P.S x)
    (e : P.m = Q.m) (s : Q.S = P.S.take x) : High Q r K := by
  obtain ⟨j,l,v⟩ := h
  have t := v.bound
  have jx : j < x := by
    by_contra h
    have j' : j = x := by omega
    subst j
    obtain ⟨z,q,u,rfl|⟨_,_,d⟩⟩ := v
    · exact b u
    · exact b d
  exact ⟨j,by rwa [← e],v.same (by rw [s];exact take_same _ _) jx⟩

end Scene

end OneY.Normalization.Table
