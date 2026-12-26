import ScaleKeeper

/-!
Contract an address at the first repeated origin. The witness records a genuine edge on the original path.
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
theorem _root_.OmegaY.Normalization.Scale.Addr.On.join {α β : ℕ → Prop}
    (v : k.On α) (w : k.On β) : k.On (fun q => α q ∧ β q) := by
  induction k with
  | sky => trivial
  | tip _ _ _ ih => exact ⟨ih v.1 w.1,v.2,w.2⟩

open scoped Classical in
noncomputable def collapse (A : Table) (o : ℕ → ℕ) (i : ℕ) : Addr → Addr
  | .sky => .sky
  | .tip P q d =>
    if P.On (Kept A o i) then .tip (P.map o) (o q) (if Kept A o i q then d else 0)
    else collapse A o i P

theorem collapse_full (z : k.On (Kept A o i)) :
    collapse A o i k = k.map o := by
  cases k with
  | sky => rw [collapse];rfl
  | tip => rw [collapse,if_pos z.1,if_pos z.2,Addr.map_tip]

def Skipped (A : Table) (o : ℕ → ℕ) (i : ℕ) (k R : Addr) :=
  ∃ (P : Addr) (q r : ℕ), R = P.tip r 0 ∧ Contains A q i ∧ Final A o i r ∧
    q < r ∧ o q = o r ∧
    (∃ j, Contains A j i ∧ A (P.tip q 0) q j) ∧
    P.tip q 0 ≤ k ∧ k < P.tip r 0

structure Rounded (A : Table) (o : ℕ → ℕ) (i : ℕ) (k R : Addr) : Prop where
  support : R.On (Final A o i)
  valid : R.Valid
  height : R.height ≤ k.height
  result : collapse A o i k = R.map o
  shape : (k.On (Kept A o i) ∧ k = R) ∨ Skipped A o i k R

theorem Rounded.continue (u : Rounded A o i P R) (z : ¬P.On (Kept A o i))
    (w : (P.tip q d).Valid) : Rounded A o i (P.tip q d) R := by
  have y : P ≠ .sky := by rintro rfl;exact z trivial
  have h := u.height
  refine ⟨u.support,u.valid,by rwa [Addr.height_tip y],
    by rw [collapse,if_neg z,u.result],.inr ?_⟩
  obtain ⟨V,j,r,rfl,b,c,t,e,x,s,g⟩ := u.shape.resolve_left (fun p => z p.1)
  refine ⟨V,j,r,rfl,b,c,t,e,x,?_,(Addr.tip_lt _ _ _).trans g⟩
  have f := s.lt_of_ne (by rintro rfl;exact (Nat.not_lt_zero d w.2.2))
  have v := x.choose_spec.2
  have a := (Addr.q_lower w.1 s (g.trans (Addr.tip_lt _ _ _)))
  have l : j < q := a.trans_lt (by exact (Addr.size_eq y).symm.trans_le w.2.1)
  exact (Addr.lt_tip (Table.valid v) l f _).le

theorem rounded_exists_aux (v : Loc A j k) (b : Contains A j i)
    (m : k.q < i → A k k.q j) (o : ℕ → ℕ) : ∃ R, Rounded A o i k R := by
  induction k generalizing j with
  | sky => exact (v.pos rfl).elim
  | tip P q d ih =>
    have w := v.valid
    have l : Contains A q i := (row_path v).trans b
    have e := chain_support v b
    by_cases p : P.On (Kept A o i)
    · have s : P.On (Final A o i) := by
        exact Addr.On.join e.1 p
      by_cases z : Kept A o i q
      · have h : (P.tip q d).On (Kept A o i) := ⟨p,z⟩
        exact ⟨P.tip q d,⟨s,l,z⟩,w,le_rfl,collapse_full h,.inl ⟨h,rfl⟩⟩
      obtain ⟨r,g,t,u⟩ := Final.represent l o
      have a := t.lt_of_ne (by rintro rfl;exact z g.2)
      have c := m (a.trans_le g.1.le)
      have h : (P.tip q 0).Valid := ⟨w.1,w.2.1,Addr.permits_down w.2.2 (Nat.zero_le _)⟩
      refine ⟨P.tip r 0,⟨s,g⟩,⟨w.1,w.2.1.trans t,h.2.2⟩,?_,?_,.inr ?_⟩
      · simp only [Addr.height];split <;> omega
      · rw [collapse,if_pos p,if_neg z,u,Addr.map_tip]
      exact ⟨P,q,r,rfl,l,g,a,u,⟨j,b,lower c (by
        rcases v.prefix with rfl|u
        · exact Loc.head _ _ _
        exact Loc.after u h.2.2) (Addr.tip_mono _ _ (Nat.zero_le _))⟩,Addr.tip_mono _ _ (Nat.zero_le _),
        Addr.tip_left _ a _ _⟩
    have t := v.prefix.resolve_left (by rintro rfl;exact p trivial)
    obtain ⟨_,u⟩ := ih (Loc.of_bit t) l (fun _ => t)
    exact ⟨_,u.continue p w⟩

theorem rounded_exists (v : Loc A i k) (o : ℕ → ℕ) : ∃ R, Rounded A o i k R :=
  rounded_exists_aux v (.inl rfl) v.source o

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.rounded_exists
