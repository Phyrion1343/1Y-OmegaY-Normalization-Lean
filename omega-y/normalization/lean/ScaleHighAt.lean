import ScaleTall

/-!
High branches, their complementary cut, and the point where a decrement can consume the last witness.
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
theorem TallAt.here (z : A g a j) (l : K < g) : TallAt A a K j :=
  ⟨j,g,z,l,.inl rfl⟩

theorem TallAt.bound (v : TallAt A a K j) : j < A.n := v.path.bound
theorem TallAt.above (v : TallAt A a K j) : a < j := v.path.lt

theorem TallAt.same (e : TallAt A a K j) (s : Same B A m) (l : j < m) : TallAt B a K j := by
  obtain ⟨i,k,v,g,z⟩ := e
  exact ⟨i,k,(s (z.le.trans_lt l)).mpr v,g,z.change s l⟩

theorem TallAt.map (e : TallAt A a K j) (h : Injects A B f) (u : StrictMono f) :
    TallAt B (f a) (K.map f) (f j) := by
  obtain ⟨i,k,v,g,rfl|z⟩ := e
  · exact .here (h.apply v) (Addr.strict u g)
  exact ⟨_,_,h.apply v,Addr.strict u g,.inr (z.map h)⟩

theorem TallAt.down (e : TallAt A a K j) (p : Peak A x L y) (l : j ≤ x)
    (except : ¬(y = a ∧ K < L)) : TallAt p.down a K j := by
  rcases l.eq_or_lt with rfl|o
  · obtain ⟨b,u,z,k,rfl|t⟩ := e
    · exact .here (p.persist z (fun ⟨v,w⟩ => except ⟨v.symm,k.trans_eq w⟩)) k
    by_cases h : b = y
    · subst b
      exact .here ((p.left_iff (lt z)).mpr z) k
    exact ⟨b,_,(p.down_same t.lt).mpr z,k,.inr (p.survives t h)⟩
  exact e.same p.down_same o

theorem cap_high (l : r < c) (left : ∀ i, r < i → i < c → TallAt A r K i)
    (right : ∀ j, c ≤ j → ¬ TallAt A r K j) : Cap A r K c := by
  refine ⟨l,?_⟩
  intro k i j cj ri ic b
  rcases ri.eq_or_lt with e|e
  · subst i
    exact ⟨rfl,le_of_not_gt (fun z => right j cj (.here b z))⟩
  exact False.elim (right j cj ((left i e ic).trans (.inr (touch b))))

namespace Scene
variable {P Q : Scene d e} {f : (ℕ → ℕ)}

def High (P : Scene d e) (r : ℕ) (K : Addr) := Tall P.S P.m r K

theorem High.live (h : High P r K) : P.m < P.S.n := by
  obtain ⟨_,l,w⟩ := h
  exact Nat.lt_of_le_of_lt l w.bound

theorem Proper.cut (h : Proper P) (v : K.Valid) (p : K ≠ .sky) (a : K.q < P.m) (u : ¬ High P K.q K) :
    ∃ c, Guard P K c := by
  let r := K.q
  classical
  let T := fun i => r < i ∧ ¬ TallAt P.S r K i
  have t : T P.m := ⟨a,fun z => u ⟨_,Nat.le_refl _,z⟩⟩
  have ex : ∃ i, T i := ⟨P.m,t⟩
  let c := Nat.find ex
  have w : T c := Nat.find_spec ex
  have l : c ≤ P.m := Nat.find_min' ex t
  have first : ∀ i, r < i → i < c → TallAt P.S r K i := by
    intro i r' j
    exact Classical.byContradiction fun n => Nat.find_min ex j ⟨r',n⟩
  have no : ∀ j, c ≤ j → ¬TallAt P.S r K j :=
    fun _ l b => w.2 (b.earlier h.core w.1 l)
  refine ⟨c,v,p,l,cap_high w.1 first no,?_⟩
  intro z
  constructor
  · exact cap_high w.1 (fun i j k => (first i j k).same P.left.same (Nat.lt_trans k z))
      (fun _ e b => w.2 ((b.earlier h.left w.1 e).same P.left.same.symm z))
  · exact cap_high w.1 (fun i j k => (first i j k).same P.right.same (Nat.lt_trans k z))
      (fun _ e b => w.2 ((b.earlier h.right w.1 e).same P.right.same.symm z))

theorem High.rebase (h : High P r K) (s : Rebase P.S Q.S f P.m)
    (e : f P.m = Q.m) : High Q (f r) (K.map f) := by
  obtain ⟨j,l,v⟩ := h
  exact ⟨_,by rw [← e];exact s.mono.monotone l,v.map s.injects s.mono⟩

theorem High.decrement (h : High P r K) (w : P.S.n = x+1)
    (p : Peak P.S x L y) (e : P.m = Q.m) (s : Same Q.S p.down (x+1))
    (except : ¬ (y = r ∧ K < L)) :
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
    obtain ⟨z,q,u,_,rfl|⟨_,d⟩⟩ := v
    · exact b u
    · exact b d
  exact ⟨j,by rwa [← e],v.same (by rw [s];exact take_same _ _) jx⟩

end Scene

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Proper.cut
