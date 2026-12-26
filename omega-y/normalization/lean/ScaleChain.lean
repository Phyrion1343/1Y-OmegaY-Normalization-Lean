import ScaleRound

/-!
Every nonempty ancestral relation sees a bottom-row address.
Only comparisons along bottom paths are assumed for auxiliary tables.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

theorem Loc.origin (s : Loc A i h) : Free A h.q h := by
  rcases s.atCol with g|⟨P,d,rfl,z⟩
  · exact (Table.loc g).free rfl
  exact ⟨_,_,rfl,z⟩

theorem Loc.prefix (s : Loc A i (P.tip q d)) : P = .sky ∨ A P P.q q := by
  obtain ⟨h,k,e,f⟩ := s.origin
  have eq : P = h := (Addr.tip.inj e).1
  subst h
  exact f

theorem Loc.move (s : Loc A i h) (v : A g i j) (e : h ≤ g) : Loc A j h :=
  Loc.of_bit (Table.root (Table.lower v s e))

theorem Loc.first (s : Loc A i h) :
    ∃ k, Loc A i (.tip .sky k 0) ∧ Addr.tip .sky k 0 ≤ h := by
  induction h generalizing i with
  | sky => exact (s.pos rfl).elim
  | tip P q d ih =>
    have v := s.valid
    have e : ∃ k, Loc A q (.tip .sky k 0) ∧ Addr.tip .sky k 0 ≤ P.tip q d := by
      rcases s.prefix with rfl|w
      · refine ⟨q,Loc.head q 0 A,?_⟩
        rcases Nat.eq_zero_or_pos d with rfl|l
        · exact le_rfl
        exact (Addr.tip_right _ _ l).le
      obtain ⟨k,b,z⟩ := ih (Loc.of_bit w)
      have l : Addr.tip .sky k 0 < P := z.lt_of_ne (by
        rintro rfl
        exact Nat.not_lt_zero d v.2.2)
      have y : k < q := by
        have t := b.root
        rw [Addr.q_tip] at t
        rcases t.eq_or_lt with rfl|t
        · exact ((Addr.lt_tip v.1 v.2.1 (Addr.lt_sky (Table.pos w)) 0).asymm l).elim
        exact t
      exact ⟨k,b,(Addr.lt_tip b.valid y l _).le⟩
    obtain ⟨k,b,z⟩ := e
    rcases (show q ≤ i from s.root).eq_or_lt with rfl|l
    · exact ⟨k,b,z⟩
    exact ⟨k,b.move (s.source l) z,z⟩

namespace Table
def BelowCol (A : Table) (i j : ℕ) : Prop := ∃ h, A h i j

theorem dest (s : A h i j) : Loc A j h := Loc.of_bit (root s)

theorem common (s : A h i j) (v : Loc A j g) : ∃ b, A b i j ∧ b ≤ g := by
  obtain ⟨p,c,e⟩ := (loc s).first
  obtain ⟨q,y,t⟩ := v.first
  rcases le_total (Addr.tip .sky p 0) (.tip .sky q 0) with d|d
  · exact ⟨_,lower s c e,d.trans t⟩
  have l : q ≤ p := le_of_not_gt fun z => d.not_gt (Addr.tip_left _ z _ _)
  have a : q ≤ i := l.trans c.root
  have f := d.trans e
  have b : q < j := a.trans_lt (lt s)
  exact ⟨_,lower s ((localize (g:=Addr.tip .sky q 0) s a f).mpr (y.source b)) f,t⟩

namespace BelowCol
theorem left (p : A.BelowCol i j) : i < j := p.elim fun _ y => lt y
theorem bound (p : A.BelowCol i j) : j < A.n := p.elim fun _ y => Table.bound y

theorem trans (p : A.BelowCol i j) (q : A.BelowCol j t) : A.BelowCol i t := by
  obtain ⟨h,y⟩ := p
  obtain ⟨g,z⟩ := q
  obtain ⟨b,s,l⟩ := common y (loc z)
  exact ⟨b,Table.trans s z l⟩

theorem chain (p : A.BelowCol i t) (q : A.BelowCol j t) (l : i < j) :
    A.BelowCol i j := by
  obtain ⟨h,y⟩ := p
  obtain ⟨g,z⟩ := q
  obtain ⟨b,s,w⟩ := common y (dest z)
  exact ⟨b,(branch z l w).mp s⟩

theorem order (p : A.BelowCol i j) : Dom (col A j) (col A i) i :=
  p.elim fun _ y => Table.order y
end BelowCol

def Compare (A : Table) (i j : ℕ) : Prop := A.Ordered ∨ A.BelowCol i j

theorem Compare.dom (p : A.Compare i j) (l : i < j) : Dom (col A j) (col A i) i :=
  p.elim (fun v => v l) BelowCol.order

theorem Compare.trans (p : A.BelowCol i j) (q : A.Compare j t) : A.Compare i t :=
  q.imp_right p.trans

theorem Compare.chain (p : A.Compare i t) (q : A.BelowCol j t) (l : i < j) :
    A.Compare i j := p.imp_right (fun b => b.chain q l)

/-- Equality strictly below a threshold is enough for its availability. -/
theorem available (p : A.Compare i j) (l : i < j)
    (v : A h h.q j) (r : h.q < i)
    (eq : ∀ {g k}, k < i → g < h → (A g k j ↔ A g k i)) : A h h.q i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_contra y
    obtain ⟨s,g,t,e,a,b⟩ := p.dom l r v y
    have d : h ≤ g := le_of_not_gt fun z => b ((eq e z).mpr a)
    have m := ih s e (Compare.trans ⟨g,a⟩ p) (e.trans l) t
      (fun w z => (eq (w.trans e) z).trans (branch a w (z.le.trans d)))
    exact y ((branch a t d).mpr m)
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.available
