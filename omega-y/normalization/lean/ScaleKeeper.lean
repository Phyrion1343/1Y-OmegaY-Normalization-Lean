import ScaleSupport

/-!
Only the last occurrence of each origin on the ancestry of the current column is retained.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Contains.live (p : Contains A i j) (o : Ordered A) (l : Live A j) : Live A i := by
  rcases p with rfl|p
  · exact l
  exact p.live o

def Kept (A : Table) (o : ℕ → ℕ) (i q : ℕ) :=
  ∀ ⦃r⦄, Contains A r i → q < r → o q ≠ o r

def Final (A : Table) (o : ℕ → ℕ) (i q : ℕ) :=
  Contains A q i ∧ Kept A o i q

theorem Kept.self (A : Table) (o : ℕ → ℕ) (i : ℕ) : Kept A o i i :=
  fun ⦃_⦄ h t => (t.not_ge h.le).elim

theorem Kept.earlier (u : Kept A o i q) (p : Contains A j i) : Kept A o j q :=
  fun ⦃_⦄ h => u (h.trans p)

theorem Final.represent (v : Contains A q i) (o : ℕ → ℕ) :
    ∃ r, Final A o i r ∧ q ≤ r ∧ o q = o r := by
  obtain ⟨r,_,⟨p,t⟩,m⟩ := finite_pick (fun r => Contains A r i ∧ o q = o r) (i+1)
    ⟨q,Nat.lt_succ_of_le v.le,v,rfl⟩
  exact ⟨r,⟨p,fun ⦃j⦄ u l e => l.not_ge (m j (Nat.lt_succ_of_le u.le) ⟨u,t.trans e⟩)⟩,
    m q (Nat.lt_succ_of_le v.le) ⟨v,rfl⟩,t⟩

theorem Tagged.increasing (u : Tagged A o n) (w : Ordered A) (l : Live A i) :
    Addr.Increasing o (Final A o i) := by
  intro q r b c y
  exact (u.along w (b.1.earlier c.1 y.le) (c.1.live w l)).lt_of_ne (b.2 c.1 y)

theorem chain_support (h : Loc A j k) (v : Contains A j i) : k.On (fun q => Contains A q i) := by
  induction k generalizing j with
  | sky => trivial
  | tip P q d ih =>
    have p : Contains A q i := (row_path h).trans v
    refine ⟨?_,p⟩
    rcases h.prefix with rfl|u
    · trivial
    exact ih (Loc.of_bit u) p

theorem AddrFinal.gap (v : k.Valid) (l : k.On (Final A o i))
    (b : Contains A r i) (e : o q = o r) (g : P.tip q 0 ≤ k) (t : k < P.tip r 0)
    (u : (P.tip r 0).Valid) (w : Ordered A) (y : Live A i) (m : Tagged A o n)
    (p : Contains A q i) : False := by
  induction k with
  | sky => exact t.not_ge (Addr.le_sky _)
  | tip K j d ih =>
    have a : q ≤ j := Addr.q_lower v g (t.trans (Addr.tip_lt _ _ _))
    rcases lt_or_ge j r with c|c
    · have j' : Contains A j i := l.2.1
      have z := m.along w (p.earlier j' a) (j'.live w y)
      have h := m.along w (j'.earlier b c.le) (b.live w y)
      exact l.2.2 b c (le_antisymm h (e ▸ z))
    exact ih v.1 l.1 (g.trans (Addr.tip_lt _ _ _).le) (Addr.peel_zero v u t c)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.AddrFinal.gap
