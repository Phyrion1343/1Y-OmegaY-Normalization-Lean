import ScaleProbe

/-!
Stable comparison at a pair of interchangeable positions.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B S : Table} {d e m : ℕ}

abbrev Condition := Table → Table → Table → Nat → Prop

structure Slot (P : Condition) (d e : Nat) (S A B : Table) (m : Nat) : Prop where
  left : Ins S A m d
  right : Ins S B m e
  ok : P S A B m

def Related (P : Condition) (d e : Nat) (A B : Table) : Prop := ∃ S m, Slot P d e S A B m

variable {P : Condition}

theorem Slot.rel (s : Slot P d e S A B m) : Related P d e A B := ⟨S,m,s⟩

def FirstMove {S : Table} {x y : ℕ} {K : Addr} (p : Peak S x K y) (B T : Table)
    (m e : Nat) : Prop := (m ≤ y ∧ Virtual p T) ∨
      (y < m ∧ Slide B T y (x-y) (x+e+1) ∧ T.n = x+e+(x-y)+1)

/-- In the second position the whole common suffix is rebased. At the first,
the visible suffix through the first seam agrees with the lowered table. -/
structure Stable (P : Condition) (d e : Nat) : Prop where
  active : ∀ {S A B m}, Slot P d e S A B m → m < S.n
  pop : ∀ {S A B m x}, Slot P d e S A B m → S.n = x+1 → Blank S x →
    Easy (Related P d e) (A.take (x+d)) (B.take (x+e))
  lower : ∀ {S A B m x K y} (s : Slot P d e S A B m), S.n = x+1 →
    ∀ (l : m ≤ x) (p : Peak S x K y), Easy (Related P d e)
      (s.left.peak l p).down (s.right.peak l p).down
  first : ∀ {S A B m x K y T X Y}, Slot P d e S A B m → S.n = x+1 →
    ∀ (p : Peak S x K y), Ins T X m d → Ins T Y m e →
      S.n < T.n → Same T p.down (x+1) → Same X A (m+d) → Same Y B (m+e) →
      FirstMove p B T m e → P T X Y m
  second : ∀ {S A B m x K y T X Y}, Slot P d e S A B m → S.n = x+1 →
    ∀ (p : Peak S x K y), y < m →
    let f := twice y (x-y) m d
    Ins T X (f m) d → Ins T Y (f m) e →
    Rebase S T f m → Rebase A X f m → Rebase B Y f m →
    (∃ V, Virtual p V ∧ Ins V T m d ∧ Same T A (m+d)) → P T X Y (f m)

theorem Stable.preserved (h : Stable P d e) : Preserved (Related P d e) where
  positive := by
    rintro A B ⟨S,m,s⟩
    have a := h.active s
    rw [s.right.width]; omega
  front := by
    rintro A B ⟨S,m,s⟩
    obtain ⟨x,w⟩ : ∃ x, S.n = x+1 := ⟨S.n-1,by have := h.active s; omega⟩
    have l : m ≤ x := by have := h.active s; omega
    have wa : A.n = x+d+1 := by rw [s.left.width,w]; omega
    have wb : B.n = x+e+1 := by rw [s.right.width,w]; omega
    rcases split_last S x with b | ⟨K,y,p⟩
    · rw [(Opened.pop wa (s.left.blank l b)).eq.1,(Opened.pop wb (s.right.blank l b)).eq.1]
      exact .single (h.pop s w b)
    · obtain ⟨X,u,_⟩ := (s.left.peak l p).virtual_exists
      obtain ⟨Y,v,_⟩ := (s.right.peak l p).virtual_exists
      rw [(Opened.copy wa _ u).eq.1,(Opened.copy wb _ v).eq.1]
      exact .single (h.lower s w l p)
  keep := by
    rintro A B ⟨S,m,s⟩
    obtain ⟨x,w⟩ : ∃ x, S.n = x+1 := ⟨S.n-1,by have := h.active s; omega⟩
    have l : m ≤ x := by have := h.active s; omega
    have wa : A.n = x+d+1 := by rw [s.left.width,w]; omega
    have wb : B.n = x+e+1 := by rw [s.right.width,w]; omega
    rcases split_last S x with b | ⟨K,y,p⟩
    · rw [(Opened.pop wa (s.left.blank l b)).eq.2,(Opened.pop wb (s.right.blank l b)).eq.2]
      exact .single s.rel
    · obtain ⟨X,u,_⟩ := (s.left.peak l p).virtual_exists
      obtain ⟨Y,v,_⟩ := (s.right.peak l p).virtual_exists
      rw [(Opened.copy wa _ u).eq.2,(Opened.copy wb _ v).eq.2]
      rcases Nat.lt_or_ge y m with a|a
      · obtain ⟨H,T,N,th,ty,ts,ha,yb,nx,nh,sn,ax,bh,sk,bt,tw⟩ := mix s.left s.right w l p a u v
        have t : S.n < T.n := by
          have := (s.right.peak l p).left
          have u1 := ty.width
          rw [v.width] at u1
          omega
        exact .tail (.single ⟨N,_,nx,nh,h.second s w p a nx nh sn ax bh sk⟩)
          ⟨T,m,th,ty,h.first s w p th ty t ts ha yb (.inr ⟨a,bt,tw⟩)⟩
      · obtain ⟨T,t,tx⟩ := s.left.inside_virtual l p u a
        obtain ⟨T',t',ty⟩ := s.right.inside_virtual l p v a
        have e' := t.unique t'
        subst T'
        refine .single ⟨T,m,tx,ty,h.first s w p tx ty (by rw [t.width,w]; have := p.left; omega) t.start ?_ ?_ (.inl ⟨a,t⟩)⟩
        · exact (u.start.restrict (by omega)).trans ((s.left.peak l p).down_same.restrict (by omega))
        · exact (v.start.restrict (by omega)).trans ((s.right.peak l p).down_same.restrict (by omega))

theorem Stable.compare (h : Stable P d e) (s : Slot P d e S A B m) : A.rho ≤ B.rho :=
  h.preserved.compare s.rel

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Stable.compare
