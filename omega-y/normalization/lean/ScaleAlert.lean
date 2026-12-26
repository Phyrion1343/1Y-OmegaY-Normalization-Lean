import ScaleRisk

/-!
Test the last root of the old controller only for a zero degree and an actual use of that row.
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
def RootAlert (A : Table) (t a : ℕ) (K : Addr) :=
  K.deg = 0 ∧ K.q < a ∧ ∃ j, t ≤ j ∧ TallAt A K.q K j ∧ A K a j

theorem alert_iff (o : Ordered A) (l : a < t) :
    RootAlert A t a K ↔ K.deg = 0 ∧ K.q < a ∧ Risk A t K ∧ Uses A t a K := by
  constructor
  · rintro ⟨h,v,j,w,r,b⟩;exact ⟨h,v,⟨j,w,r⟩,j,w,b⟩
  rintro ⟨d,v,h,j,w,b⟩
  exact ⟨d,v,j,w,((h.earlier l.le).at_start o v).trans (.inr (touch b)),b⟩

theorem Secured.of_predecessor (o : Ordered A) (l : a < t)
    (u : ¬ Tall A t a (K.lip a)) (e : ¬ RootAlert A t a K)
    (p : Peak G m K a) (s : Same A G (a+1))
    (a' : ∀ {k}, X k a (a+n) ↔ p.down k a m) :
    Secured A X t a n := by
  have v := s.loc (h:=K) (Nat.lt_succ_self a)
  refine .inr ⟨K,v.mpr (loc p.bit),fun h k => a'.mpr (p.edge_iff.mpr
    ⟨(s.loc (Nat.lt_succ_self _)).mp h,k⟩),fun w => not_tall u w,?_⟩
  exact fun d q g h => e ((alert_iff o l).mpr ⟨d,q,h,g⟩)

theorem Secured.same (h : Secured A X t a n) (s : Same F X (a+n+1)) :
    Secured A F t a n := by
  rcases h with h|⟨k,q,l,z,g⟩
  · exact .inl fun v => (s (Nat.lt_succ_self _)).mpr (h v)
  exact .inr ⟨k,q,fun v w => (s (Nat.lt_succ_self _)).mpr (l v w),z,g⟩

theorem Mismatch.secured {p : Peak G m K a} (h : Mismatch p X Z x n)
    (s : Same A X (a+1)) (o : Ordered A) (l : a < t)
    (u : ¬ Tall A t a (K.lip a)) (e : ¬ RootAlert A t a K) :
    Secured A X t a ((n+1)*(m-a)) :=
  Secured.of_predecessor o l u e p (s.trans (h.same.restrict p.left))
    (h.seam le_rfl)

theorem Secured.of_bit (s : Same A X (a+1))
    (z : X K a (a+n)) (v : ¬ Tall A t a K) : Secured A X t a n := by
  left
  intro k g
  have h := not_tall v g
  obtain ⟨_,_,w⟩ := g
  exact lower z ((s.loc (Nat.lt_succ_self _)).mp (loc w)) h

theorem Paste.project (p : Paste S F W (a+1)) (i : Ins S A (a+1) n)
    (_l : a < x) (o : Ordered A) (f : Ordered F) (w : F.n = x+1)
    (s : Same F A x) (u : Short A x F x x)
    (g : x ≤ a+1+n ∨ Touch A (a+1+n) x) : Ordered W :=
  p.ordered (i.ordered o) f (Accept.project i o s w u g)

end Table

end OmegaY.Normalization.Scale
