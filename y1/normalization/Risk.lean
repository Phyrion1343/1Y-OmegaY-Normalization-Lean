import Window
import HighAt
import Paste

/-! # Expressing suffix risks directly in the original table -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A S X F : Table} {m K r t k q i j a d u n y w : Nat}

/-- The suffix starting at t reaches a child based above (K,r).
The threshold here is rooted at its own endpoint r. -/
def Risk (A : Table) (t r K : Nat) := ∃ j, t ≤ j ∧ HighAt A r K j

def Uses (A : Table) (t a k q : Nat) := ∃ j, t ≤ j ∧ A k q a j

theorem Uses.earlier (h : Uses A t a k q) (l : u ≤ t) : Uses A u a k q := by
  obtain ⟨_,v,g⟩ := h
  exact ⟨_,Nat.le_trans l v,g⟩

theorem Risk.earlier (h : Risk A t r K) (l : u ≤ t) : Risk A u r K := by
  obtain ⟨_,v,g⟩ := h
  exact ⟨_,Nat.le_trans l v,g⟩

theorem Risk.at_start (h : Risk A t r K) (o : Ordered A) (l : r < t) : HighAt A r K t := by
  obtain ⟨_,v,g⟩ := h
  exact g.earlier o l v

theorem Ins.uses (h : Ins S A m d) (l : a < m) :
    Uses S m a k q ↔ Uses A (m+d) a k q := by
  constructor
  · rintro ⟨j,w,z⟩
    exact ⟨_,by rw [push_right _ w];omega,(h.early_bit l).mpr z⟩
  · rintro ⟨j,w,z⟩
    have e : push m d (j-d) = j := by rw [push_right _ (by omega : m ≤ j-d)];omega
    exact ⟨j-d,by omega,(h.early_bit l).mp (by rwa [e])⟩

theorem Ins.risk (h : Ins S A m d) (l : r < m) :
    Risk S m r K ↔ Risk A (m+d) r K := by
  constructor
  · rintro ⟨j,w,z⟩
    have y := z.map h.rebase.injects
    change HighAt A (push m d r) K (push m d j) at y
    rw [push_left _ l,push_right _ w] at y
    exact ⟨_,by omega,y⟩
  rintro ⟨j,w,b,q,z,e⟩
  have v : b < m ∨ m+d ≤ b := by
    rcases e with e|e
    · omega
    rcases Nat.lt_or_ge b m with c|c
    · exact .inl c
    obtain ⟨_,_,u⟩ := e
    exact .inr (Nat.le_of_not_lt (fun g => h.free c g w u))
  have p : push m d (pull m d b) = b := by
    rcases v with v|v
    · rw [pull_left _ (Nat.le_of_lt v),push_left _ v]
    exact push_pull v
  have j' : push m d (j-d) = j := by rw [push_right _ (by omega : m ≤ j-d)];omega
  refine ⟨j-d,by omega,pull m d b,q,(h.early_bit l).mp (by rwa [p]),?_⟩
  rcases e with e|⟨k',q',s⟩
  · exact .inl ((push_inj m d).mp (by rw [p,j',e]))
  right
  rw [← j'] at s
  exact ⟨_,pull m d q',h.rel.mp (by rw [p,h.free.undo (root s)];exact s)⟩

/-- The old connection is sufficient, with a possible one-row
exception. The exception must have a protected row root. -/
def Secured (A X : Table) (t a n : Nat) :=
  (∀ {k q}, Uses A t a k q → X k q a (a+n)) ∨
  ∃ K r, r ≤ a ∧ ¬Risk A t r K ∧
    (∀ {k q}, Uses A t a k q → X k q a (a+n) ∨ k = K ∧ q = r) ∧
    (∀ {k q}, Uses A t a k q → k < K ∨ k = K ∧ q ≤ r)

theorem Secured.omit (h : Secured A X (a+1+d) a n) (s : Ins S A (a+1) d) :
    Secured S X (a+1) a n := by
  rcases h with h|⟨K,r,l,u,t,w⟩
  · exact .inl (fun z => h ((s.uses (Nat.lt_succ_self a)).mp z))
  exact .inr ⟨K,r,l,fun e => u ((s.risk (Nat.lt_succ_of_le l)).mp e),
    fun z => t ((s.uses (Nat.lt_succ_self a)).mp z),
    fun z => w ((s.uses (Nat.lt_succ_self a)).mp z)⟩

namespace Scene
variable {P : Scene d w}

theorem used_iff : Used P k q ↔ Uses P.S P.m P.a k q := by
  constructor
  · rintro ⟨_,v⟩;exact ⟨_,lt v,v⟩
  · rintro ⟨_,_,v⟩;exact ⟨_,v⟩

theorem Proper.secure (o : Proper P) (h : Secured P.S X P.m P.a n) : Supports P X n := by
  rcases h with h|⟨K,r,l,v,t,u⟩
  · exact .inl fun b => h (used_iff.mp b)
  obtain ⟨c,z⟩ := o.cut (Nat.lt_succ_of_le l) v
  refine .inr ⟨_,_,_,z,fun b => t (used_iff.mp b),?_⟩
  rintro ⟨k,q,b,f⟩
  have := u (used_iff.mp b);omega

theorem Proper.safe (o : Proper P) (l : r ≤ P.a)
    (h : ¬ Risk P.S P.m r K) : Safe P X n K r :=
  .inr (.inl (o.cut (Nat.lt_succ_of_le l) h))

end Scene

end OneY.Normalization.Table
