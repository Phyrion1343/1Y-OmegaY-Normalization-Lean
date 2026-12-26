import ScaleOrderedMove

/-!
An exact initial interval for the high direct children at any given column. The last column in it need not itself have a high reference.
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
def Uses (A : Table) (t a : ℕ) (k : Addr) := ∃ j, t ≤ j ∧ A k a j

/-- The high initial segment of the bottom subtree at a, with
threshold the row K. The segment includes the entire last branch,
even if the last column itself has dropped below the threshold. -/
def TallAt (A : Table) (a : ℕ) (K : Addr) (j : ℕ) :=
  ∃ i k, A k a i ∧ K < k ∧ Contains A i j

def Tall (A : Table) (t a : ℕ) (K : Addr) := ∃ j, t ≤ j ∧ TallAt A a K j

def EndAt (A : Table) (a : ℕ) (K : Addr) (j : ℕ) :=
  TallAt A a K j ∧ ¬ Tall A (j+1) a K

theorem TallAt.path (h : TallAt A a K j) : Touch A a j := by
  obtain ⟨_,_,v,_,rfl|w⟩ := h
  · exact touch v
  exact (touch v).trans w

theorem TallAt.trans (h : TallAt A a K j) (t : Contains A j x) : TallAt A a K x := by
  obtain ⟨_,_,v,g,u⟩ := h
  exact ⟨_,_,v,g,u.trans t⟩

theorem TallAt.direct (h : TallAt A a K j) (o : Ordered A) :
    ∃ b k, Child A a b ∧ Contains A b j ∧ A k a b ∧ K < k := by
  obtain ⟨i,k,u,s,z⟩ := h
  obtain ⟨b,g,w⟩ := (touch u).child
  exact ⟨b,k,g,w.trans z,g.height o w.le u,s⟩

theorem TallAt.earlier (h : TallAt A a K j) (o : Ordered A) (l : a < i) (w : i ≤ j) :
    TallAt A a K i := by
  obtain ⟨b,k,v,u,z,s⟩ := h.direct o
  rcases Nat.lt_or_ge i b with e|e
  · obtain ⟨c,g,r⟩ := (o.interval h.path l w).child
    exact ⟨c,k,g.height o (Nat.le_trans r.le (Nat.le_of_lt e)) z,s,r⟩
  exact ⟨b,k,z,s,o.between u e w⟩

theorem Tall.earlier (h : Tall A t a K) (l : m ≤ t) : Tall A m a K := by
  obtain ⟨j,v,g⟩ := h
  exact ⟨j,Nat.le_trans l v,g⟩

theorem Tall.at_start (h : Tall A t a K) (o : Ordered A) (l : a < t) :
    TallAt A a K t := by
  obtain ⟨j,v,g⟩ := h
  exact g.earlier o l v

theorem Tall.last (h : Tall A t a K) : ∃ j, t ≤ j ∧ EndAt A a K j := by
  obtain ⟨j,v,g⟩ := h
  suffices ∀ b, ∀ i, A.n-i = b → TallAt A a K i →
      ∃ j, i ≤ j ∧ EndAt A a K j by
    obtain ⟨_,r',u⟩ := this _ j rfl g
    exact ⟨_,Nat.le_trans v r',u⟩
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro i e z
    by_cases u : Tall A (i+1) a K
    · obtain ⟨j',v',z'⟩ := u
      have n := z'.path.bound
      obtain ⟨j'',v'',w⟩ := ih (A.n-j') (by omega) j' rfl z'
      exact ⟨j'',by omega,w⟩
    · exact ⟨i,Nat.le_refl _,z,u⟩

theorem EndAt.no_later (h : EndAt A a K j) (o : Ordered A) :
    Free A (a+1) (j-a) := by
  intro k i t l u w b
  have g := h.1.path.lt
  exact h.2 ⟨_,by omega,(h.1.earlier o l (by omega)).trans (.inr (touch b))⟩

theorem not_tall (z : ¬Tall A t a K) (v : Uses A t a M) :
    M ≤ K := by
  obtain ⟨j,l,b⟩ := v
  exact le_of_not_gt fun h => z ⟨j,l,j,M,b,h,.inl rfl⟩

theorem EndAt.unique (h : EndAt A a K j) (g : EndAt A a K i) : j = i := by
  rcases Nat.lt_trichotomy j i with l|l|l
  · exact False.elim (h.2 ⟨_,l,g.1⟩)
  · exact l
  · exact False.elim (g.2 ⟨_,l,h.1⟩)

theorem EndAt.gap (h : EndAt A a K j) (o : Ordered A)
    (l : a < i) (v : i ≤ j) :
    (∃ k, A k a i ∧ K < k) ∨ ∃ b, a < b ∧ Touch A b i := by
  obtain ⟨b,k,g,w,p,s⟩ := (h.1.earlier o l v).direct o
  rcases w with t|t
  · subst b; exact .inl ⟨k,p,s⟩
  exact .inr ⟨b,g.path.lt,t⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Tall.last
