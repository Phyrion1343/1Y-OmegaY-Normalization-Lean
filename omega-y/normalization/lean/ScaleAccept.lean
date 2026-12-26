import ScaleHighAt

/-!
A numerical order test for a prefix followed by an independent suffix.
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
variable {k : Addr}
/-- Compare the part of suffix column t before m against column j
of a proposed prefix. Coordinates beyond the cut count as blank. -/
def Allows (S A : Table) (m j t : Nat) :=
  ∀ ⦃k i⦄, i < m → S k i t → ¬ A k i j →
    ∃ b u, i < b ∧ A u b j ∧ (b < m → ¬ S u b t)

def Accept (S A : Table) (m : Nat) :=
  ∀ ⦃j t⦄, m ≤ j → j < A.n → m ≤ t → t < S.n → Allows S A m j t

theorem Allows.change (h : Allows S A m j t) (g : Same B A n) (l : j < n) :
    Allows S B m j t := by
  intro k i a z w
  obtain ⟨b,u,f,e,r⟩ := h a z (fun y => w ((g l).mpr y))
  exact ⟨_,_,f,(g l).mpr e,r⟩

theorem Allows.larger (h : Allows S A m j t) (g : Short A j B j j)
    (_l : m ≤ j) (s : Same A B j) : Allows S B m j t := by
  obtain ⟨p,u⟩ := g.diff
  intro k i a z w
  by_cases a' : A k i j
  · have lo : i < p := Nat.lt_of_not_ge (by
      intro v
      rcases Nat.eq_or_lt_of_le v with v|v
      · subst i;exact w (u.mono s a')
      · exact w ((u.right v).mp a'))
    obtain ⟨u',b,c⟩ := u.bit
    by_cases r : p < m ∧ S u' p t
    · obtain ⟨v,k',e',g',n'⟩ := h r.1 r.2 c
      exact ⟨_,_,Nat.lt_trans lo e',(u.right e').mp g',n'⟩
    exact ⟨p,_,lo,b,fun y y' => r ⟨y,y'⟩⟩
  obtain ⟨b,k',ib,v,e⟩ := h a z a'
  rcases Nat.lt_trichotomy p b with e'|e'|e'
  · exact ⟨b,k',ib,(u.right e').mp v,e⟩
  · subst b;exact ⟨p,k',ib,u.mono s v,e⟩
  obtain ⟨k'',b',c⟩ := u.bit
  by_cases r : p < m ∧ S k'' p t
  · obtain ⟨v',k',e'',g',n'⟩ := h r.1 r.2 c
    exact ⟨_,_,Nat.lt_trans ib (Nat.lt_trans e' e''),(u.right e'').mp g',n'⟩
  exact ⟨p,_,Nat.lt_trans ib e',b',fun y y' => r ⟨y,y'⟩⟩

theorem allows_touch (h : Touch A i j) (l : m ≤ i) (S : Table) (t : Nat) :
    Allows S A m j t := by
  obtain ⟨_,b⟩ := h
  exact fun ⦃_ _⦄ a _ _ => ⟨_,_,Nat.lt_of_lt_of_le a l,b,fun w => by omega⟩

theorem Ins.early_bit (h : Ins S A m d) (l : i < m) :
    A k i (push m d t) ↔ S k i t := by
  exact Slide.early (h.restricts (t+1)) (Nat.lt_succ_self _) l

theorem Ins.allowed (h : Ins S A m d) (o : Ordered A) (l : m ≤ j)
    (w : j ≤ push m d t) : Allows S A m j t := by
  intro k i a z v
  have b := (h.early_bit a).mpr z
  rcases Nat.eq_or_lt_of_le w with r|r
  · exact False.elim (v (r.symm ▸ b))
  obtain ⟨b',_,i',_,z',v'⟩ := o r (Nat.lt_of_lt_of_le a l) b v
  exact ⟨b',_,i',z',fun w' u' => v' ((h.early_bit w').mpr u')⟩

theorem Ins.follows (h : Ins S A m d) (o : Ordered S) (l : i < j) :
    Dom (col A (push m d j)) (col A (push m d i)) (push m d i) := by
  intro b k u a z
  obtain ⟨g,t,rfl,rfl,v⟩ := h.old a
  have s := pushMono m d
  obtain ⟨u,k,b,e,w,y⟩ := o l (s.lt_iff_lt.mp u) v (fun c => z (h.rel.mpr c))
  exact ⟨_,_,s b,s e,h.rel.mpr w,fun t => y (h.rel.mp t)⟩

theorem Ins.paste_ordered (h : Ins S A m d) (o : Ordered S)
    (p : Ordered (A.take (m+d))) (g : Accept S (A.take (m+d)) m) :
    Ordered A := by
  intro j t l i k e z w
  rcases Nat.lt_or_ge t (m+d) with b|b
  · have f := p l
    rw [(take_same A _).colEq b,(take_same A _).colEq (l.trans b)] at f
    exact f e z w
  have v := bound z
  rw [h.width] at v
  have r : push m d (t-d) = t := by rw [push_right (by omega : m ≤ t-d)];omega
  by_cases a : m ≤ j ∧ j < m+d
  · have u : i < m := Nat.lt_of_not_ge fun y => h.free y (by omega) b z
    have z' := (h.early_bit (t:=t-d) u).mp (by rwa [r] : A k i (push m d (t-d)))
    have hj : j < (A.take (m+d)).n := by rw [take_n,h.width];omega
    obtain ⟨c,k',f,g',s⟩ := (g a.1 hj (by omega) (by omega)).change
      (take_same A _).symm a.2 u z' w
    refine ⟨c,_,f,lt g',g',?_⟩
    intro y
    have u' : c < m := Nat.lt_of_not_ge fun n => h.free n (by have := lt g';omega) b y
    exact s u' ((h.early_bit u').mp (by rwa [r]))
  have c : push m d (pull m d j) = j := by
    rcases Nat.lt_or_ge j m with u|u
    · rw [pull_left u,push_left u]
    exact push_pull (by omega)
  have s := h.follows o (by
    show pull m d j < t-d
    exact Nat.lt_of_not_ge (fun v => Nat.not_le.mpr l (by rw [← c,← r];exact (pushMono m d).monotone v)))
  rw [c,r] at s
  exact s e z w

end Table

end OmegaY.Normalization.Scale
