import Tree
import OrderedMove

/-! # Keeping the numerical column condition under a change of prefix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {S A B T X Y : Table} {m j t d e n k q i : Nat}

/-- Compare the part of suffix column t before m against column j
of a proposed prefix. Coordinates beyond the cut count as blank. -/
def Allows (S A : Table) (m j t : Nat) :=
  ∀ ⦃k q i⦄, i < m → S k q i t → ¬ A k q i j →
    ∃ b u v, i < b ∧ A u v b j ∧ (b < m → ¬ S u v b t)

def Accept (S A : Table) (m : Nat) :=
  ∀ ⦃j t⦄, m ≤ j → j < A.n → m ≤ t → t < S.n → Allows S A m j t

theorem Allows.change (h : Allows S A m j t) (g : Same B A n) (l : j < n) :
    Allows S B m j t := by
  intro k q i a z w
  obtain ⟨b,u,v,f,e,r⟩ := h a z (fun y => w ((g l).mpr y))
  exact ⟨_,_,_,f,(g l).mpr e,r⟩

theorem Allows.larger (h : Allows S A m j t) (g : Short A j B j j)
    (_l : m ≤ j) (s : Same A B j) : Allows S B m j t := by
  obtain ⟨p,u⟩ := g.diff
  intro k q i a z w
  by_cases a' : A k q i j
  · have lo : i < p := Nat.lt_of_not_ge (by
      intro v
      rcases Nat.eq_or_lt_of_le v with v|v
      · subst i;exact w (u.mono s a')
      · exact w ((u.right v).mp a'))
    obtain ⟨u',v',b,c⟩ := u.bit
    by_cases r : p < m ∧ S u' v' p t
    · obtain ⟨v,k',q',e',g',n'⟩ := h r.1 r.2 c
      exact ⟨_,_,_,Nat.lt_trans lo e',(u.right e').mp g',n'⟩
    exact ⟨p,_,_,lo,b,fun y y' => r ⟨y,y'⟩⟩
  obtain ⟨b,k',q',ib,v,e⟩ := h a z a'
  rcases Nat.lt_trichotomy p b with e'|e'|e'
  · exact ⟨b,k',q',ib,(u.right e').mp v,e⟩
  · subst b;exact ⟨p,k',q',ib,u.mono s v,e⟩
  obtain ⟨k'',q'',b',c⟩ := u.bit
  by_cases r : p < m ∧ S k'' q'' p t
  · obtain ⟨v',k',q',e'',g',n'⟩ := h r.1 r.2 c
    exact ⟨_,_,_,Nat.lt_trans ib (Nat.lt_trans e' e''),(u.right e'').mp g',n'⟩
  exact ⟨p,_,_,Nat.lt_trans ib e',b',fun y y' => r ⟨y,y'⟩⟩

theorem allows_touch (h : Touch A i j) (l : m ≤ i) (S : Table) (t : Nat) :
    Allows S A m j t := by
  obtain ⟨_,_,b⟩ := h
  exact fun ⦃_ _ _⦄ a _ _ => ⟨_,_,_,Nat.lt_of_lt_of_le a l,b,fun w => by omega⟩

theorem Ins.early_bit (h : Ins S A m d) (l : i < m) :
    A k q i (push m d t) ↔ S k q i t := by
  by_cases v : q ≤ i
  · have b := h.rel (k:=k) (q:=q) (i:=i) (j:=t)
    rwa [push_left d l,push_left _ (Nat.lt_of_le_of_lt v l)] at b
  exact iff_of_false (fun z => v (le z)) (fun z => v (le z))

theorem Ins.allowed (h : Ins S A m d) (o : Ordered A) (l : m ≤ j)
    (w : j ≤ push m d t) : Allows S A m j t := by
  intro k q i a z v
  have b := (h.early_bit a).mpr z
  rcases Nat.eq_or_lt_of_le w with r|r
  · exact False.elim (v (r.symm ▸ b))
  obtain ⟨b',_,_,i',_,z',v'⟩ := o r (Nat.lt_of_lt_of_le a l) b v
  exact ⟨b',_,_,i',z',fun w' u' => v' ((h.early_bit w').mpr u')⟩

theorem Ins.follows (h : Ins S A m d) (o : Ordered S) (l : i < j) :
    Behind A (push m d i) (push m d j) (push m d i) := by
  intro k q b u a z
  have w : pull m d b < i := by
    have eq := h.free.undo a
    rw [← eq] at u
    exact Nat.lt_of_not_ge (fun e => Nat.not_le.mpr u (push_mono _ _ e))
  have eq := h.free.undo a
  have eq' := h.free.undo (root a)
  have v : S k (pull m d q) (pull m d b) j := h.rel.mp (by rw [eq,eq'];exact a)
  obtain ⟨n,k',q',t',e,b',z'⟩ := o l w v (fun c => z (by
    have y := h.rel.mpr c
    rwa [eq,eq'] at y))
  exact ⟨_,_,_,by rw [← eq];exact push_strict m d t',push_strict m d e,h.rel.mpr b',
    fun y => z' (h.rel.mp y)⟩

theorem Ins.paste_ordered (h : Ins S A m d) (o : Ordered S)
    (p : Ordered (A.take (m+d))) (g : Accept S (A.take (m+d)) m) :
    Ordered A := by
  intro j t l k q i e z w
  rcases Nat.lt_or_ge t (m+d) with b|b
  · exact ((p l).same (take_same _ _).symm (Nat.lt_trans l b) b) e z w
  have v := bound z
  rw [h.width] at v
  have r : push m d (t-d) = t := by rw [push_right _ (by omega : m ≤ t-d)];omega
  by_cases a : m ≤ j ∧ j < m+d
  · have u : i < m := Nat.lt_of_not_ge fun y => h.free y (by omega) b z
    have z' := (h.early_bit (t:=t-d) u).mp (by rwa [r] : A k q i (push m d (t-d)))
    have hj : j < (A.take (m+d)).n := by rw [take_n,h.width];omega
    obtain ⟨c,k',q',f,g',s⟩ := (g a.1 hj (by omega) (by omega)).change
      (take_same A _).symm a.2 u z' w
    refine ⟨c,_,_,f,lt g',g',?_⟩
    intro y
    have u' : c < m := Nat.lt_of_not_ge fun n => h.free n (by have := lt g';omega) b y
    exact s u' ((h.early_bit u').mp (by rwa [r]))
  have c : push m d (pull m d j) = j := by
    rcases Nat.lt_or_ge j m with u|u
    · rw [pull_left _ (Nat.le_of_lt u),push_left _ u]
    exact push_pull (by omega)
  have s := h.follows o (by
    show pull m d j < t-d
    exact Nat.lt_of_not_ge (fun v => Nat.not_le.mpr l (by rw [← c,← r];exact push_mono _ _ v)))
  rw [c,r] at s
  exact s e z w

end OneY.Normalization.Table
