import ScalePaste

/-!
Criteria for a suffix cut, tested on the table before its detached interval is removed.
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
abbrev Risk (A : Table) (t : ℕ) (K : Addr) := Tall A t K.q K

theorem Uses.earlier (h : Uses A t a K) (l : m ≤ t) : Uses A m a K := by
  obtain ⟨_,v,g⟩ := h
  exact ⟨_,l.trans v,g⟩

theorem Ins.uses (h : Ins S A m d) (l : a < m) :
    Uses S m a K ↔ Uses A (m+d) a K := by
  constructor
  · rintro ⟨j,w,z⟩
    exact ⟨_,by rw [push_right w];omega,(h.early_bit l).mpr z⟩
  rintro ⟨j,w,z⟩
  have e : push m d (j-d) = j := by rw [push_right (by omega : m ≤ j-d)];omega
  exact ⟨j-d,by omega,(h.early_bit l).mp (by rwa [e])⟩

theorem Ins.tall (h : Ins S A m d) (l : a < m) :
    Tall S m a K ↔ Tall A (m+d) a K := by
  constructor
  · rintro ⟨j,w,b,g,v,e,rfl|r⟩
    · exact ⟨_,by rw [push_right w];omega,.here ((h.early_bit l).mpr v) e⟩
    exact ⟨_,by rw [push_right w];omega,_,_,(h.early_bit l).mpr v,e,.inr (r.map h.rebase.injects)⟩
  rintro ⟨j,w,b,g,v,e,r⟩
  have u : push m d (j-d) = j := by rw [push_right (by omega : m ≤ j-d)];omega
  refine ⟨j-d,by omega,?_⟩
  rcases r with rfl|⟨k,t⟩
  · exact .here ((h.early_bit l).mp (by rwa [u])) e
  rw [← u] at t
  obtain ⟨_,i,rfl,rfl,t₀⟩ := h.old t
  exact ⟨i,_,(h.early_bit l).mp v,e,.inr (touch t₀)⟩

theorem Ins.risk (h : Ins S A m d) (l : K.q < m) :
    Risk S m K ↔ Risk A (m+d) K := h.tall l

/-- Either all rows needed by the suffix are present at the join, or a single
address and its lip suffice. A last root of degree zero may require a cut. -/
def Secured (A X : Table) (t a n : ℕ) :=
  (∀ {k}, Uses A t a k → X k a (a+n)) ∨
  ∃ K, Loc A a K ∧
    (∀ {k}, Loc A a k → k < K → X k a (a+n)) ∧
    (∀ {k}, Uses A t a k → k ≤ K.lip a) ∧
    (K.deg = 0 → K.q < a → Uses A t a K → ¬ Risk A t K)

theorem Secured.omit (h : Secured A X (a+1+d) a n) (s : Ins S A (a+1) d) :
    Secured S X (a+1) a n := by
  have l := Nat.lt_succ_self a
  rcases h with h|⟨K,v,b,w,r⟩
  · exact .inl (fun z => h ((s.uses l).mp z))
  exact .inr ⟨K,(s.same.loc l).mp v,fun z => b ((s.same.loc l).mpr z),
    fun z => w ((s.uses l).mp z),
    fun d q t h => r d q ((s.uses l).mp t) ((s.risk (q.trans l)).mp h)⟩

namespace Scene
variable {P : Scene d e}

theorem used_iff : Used P K ↔ Uses P.S P.m P.a K := by
  constructor
  · rintro ⟨_,v⟩;exact ⟨_,lt v,v⟩
  · rintro ⟨_,_,v⟩;exact ⟨_,v⟩

theorem Proper.secure (o : Proper P) (h : Secured P.S X P.m P.a n) : Supports P X n := by
  rcases h with h|⟨K,v,b,t,u⟩
  · exact .all fun b => h (used_iff.mp b)
  exact .roof v b (fun z => t (used_iff.mp z)) (fun l q z =>
    o.cut v.valid v.pos (Nat.lt_succ_of_le v.root) (u l q (used_iff.mp z)))

theorem Proper.safe (o : Proper P) (v : K.Valid) (p : K ≠ .sky)
    (h : ¬ Risk P.S P.m K) : Safe P K := by
  rcases lt_or_ge P.a K.q with l|l
  · exact .inl l
  exact .inr (o.cut v p (Nat.lt_succ_of_le l) h)

end Scene

end Table

end OmegaY.Normalization.Scale
