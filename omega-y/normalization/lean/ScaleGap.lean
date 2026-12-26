import ScaleChain

/-!
Availability at an insertion. The first coordinate in the gap
is replaced by the old cut with exponent zero. Every later pair is
discarded, even when it is itself in the image.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
def MatchBelow (A : Table) (a i : ℕ) (h : Addr) : Prop :=
  ∀ ⦃g t⦄, t < a → g < h → (A g t i ↔ A g t a)

theorem MatchBelow.extend (m : A.MatchBelow a i (P.tip i k)) (e : a ≤ i) :
    A.MatchBelow a i P := by
  intro g t l b
  have f : t + 1 ≤ i := (show t + 1 ≤ a from l).trans e
  exact ⟨fun p => (m l (Addr.lt_tip (valid p) ((size p).trans f) b k)).mp p,
    fun p => (m l (Addr.lt_tip (valid p) ((size p).trans f) b k)).mpr p⟩

theorem Loc_self (s : Loc A i h) : Loc A h.q h :=
  ⟨s.valid,.inr s.origin⟩

theorem gap_round
    (ord : ∀ i, a < i → A.BelowCol i (ξ) → A.Compare a i)
    (s : Loc A h.q h) (y : a ≤ h.q) (path : A.BelowCol h.q (ξ))
    (align : A.MatchBelow a h.q h) :
    ∃ P : Addr, Loc A a (P.tip a 0) ∧ Round (μ) h (P.tip a 0) := by
  induction h with
  | sky => exact (s.pos rfl).elim
  | tip P i k ih =>
    simp only [Addr.q_tip] at s y path align
    have l (j : ℕ) (t : j < a) : μ j < i := by
      rw [push_left t]
      exact t.trans_le y
    have r : i < μ a := by rw [push_at]; exact path.left
    have z := align.extend y
    rcases s.prefix with rfl|v
    · have b := Loc.head a 0 A
      exact ⟨_,b,Round.gap (pushMono a d) l r b.valid k⟩
    rcases lt_or_ge P.q a with f|f
    · have b : A P P.q a := by
        rcases y.eq_or_lt with rfl|t
        · exact v
        exact available (ord _ t path) t v f (fun u v => z u v)
      have g : P.permits 0 := by
        rw [Addr.permits_iff (pos v)]
        exact Nat.zero_lt_of_lt ((Addr.permits_iff (pos v)).mp s.valid.2.2)
      have w := Loc.after b g
      have c := Round.gap (pushMono a d) l r w.valid k
      rw [map_left (valid v) ((Addr.size_eq (pos v)).trans_le f)] at c
      exact ⟨_,w,c⟩
    have c : A.MatchBelow a P.q P := fun ⦃_ _⦄ t b =>
      (branch v (t.trans_le f) b.le).symm.trans (z t b)
    obtain ⟨R,o,e⟩ := ih (loc v) f (BelowCol.trans ⟨_,v⟩ path) c
    exact ⟨R,o,e.further_gap (pushMono a d) l k⟩

structure Anchor (A B : Table) (a d : ℕ) : Prop where
  before : Same A B a
  root : Agree (col A a) (col B (a+d)) a
  mid : ∀ i, a ≤ i → B.BelowCol i (a+d) → col B a = col A a ∧ (i = a ∨ B.Compare a i)

namespace Anchor
theorem basic (o : B.Ordered) (e : Same A B (a+1)) (r : Agree (col A a) (col B (ξ)) a) :
    Anchor A B a d :=
  ⟨e.restrict (Nat.le_succ _),r,fun _ _ _ => ⟨e.symm.colEq (Nat.lt_succ_self _),.inr (.inl o)⟩⟩

theorem above (s : Anchor A B a d) (v : B h h.q (ξ)) (l : a ≤ h.q) :
    ∃ P : Addr, Loc A a (P.tip a 0) ∧ Round (μ) h (P.tip a 0) := by
  obtain ⟨e,_⟩ := s.mid h.q l ⟨h,v⟩
  have z : Agree (col B a) (col B (ξ)) a := by rw [e]; exact s.root
  have o : ∀ i, a < i → B.BelowCol i (ξ) → B.Compare a i :=
    fun i y p => (s.mid i y.le p).2.resolve_left y.ne'
  have f : B.MatchBelow a h.q h := fun ⦃_ _⦄ k b =>
    (branch v (k.trans_le l) b.le).symm.trans (z k).symm
  obtain ⟨P,t,g⟩ := gap_round o (loc v) l ⟨_,v⟩ f
  exact ⟨P,(Loc.transfer e).mp t,g⟩

theorem real (s : Anchor A B a d) (v : B h h.q (ξ)) :
    ∃ g, Loc A a g ∧ Round (μ) h g := by
  rcases lt_or_ge h.q a with k|k
  · have r := (s.root k).mpr v
    have eq := map_left (d:=d) (valid v) ((Addr.size_eq (pos v)).trans_le k)
    exact ⟨h,Loc.of_bit r,by nth_rw 1 [← eq]; exact Round.same (pushMono _ _) (valid v)⟩
  obtain ⟨P,t,g⟩ := s.above v k
  exact ⟨_,t,g⟩
end Anchor

variable {f : ℕ → ℕ}

def Rounding (A B : Table) (f : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ ⦃g⦄, Loc B (f i) g → ∃ h, Loc A i h ∧ Round f g h

theorem Rounding.of_real (m : StrictMono f)
    (r : ∀ {g}, B g g.q (f i) → ∃ h, Loc A i h ∧ Round f g h) : Rounding A B f i := by
  intro g e
  rcases e.atCol with t|⟨P,k,rfl,p⟩
  · exact r t
  rcases p with rfl|p
  · have v := Loc.head i k A
    exact ⟨_,v,Round.same m v.valid⟩
  obtain ⟨h,s,y⟩ := r p
  by_cases eq : P = h.map f
  · subst P
    have l := lt p
    rw [Addr.q_map s.pos] at l
    have v := Loc.after (s.source (m.lt_iff_lt.mp l)) (Addr.permits_map.mp e.valid.2.2)
    exact ⟨_,v,Round.same m v.valid⟩
  exact ⟨h,s,y.further m eq (m.monotone s.root) k⟩

theorem Anchor.round (s : Anchor A B a d) : Rounding A B (μ) a := by
  apply Rounding.of_real (pushMono _ _)
  rw [push_at]
  exact fun {_} v => s.real v

theorem Rounding.iff_le (r : Rounding A B f i) (m : StrictMono f)
    (l : Loc B (f i) g) (h : u.Valid) (e : g ≤ u.map f) :
    ∃ b, Loc A i b ∧ Round f g b ∧ b ≤ u := by
  obtain ⟨b,s,y⟩ := r l
  exact ⟨b,s,y,(y.iff_le m h).mp e⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Anchor.round
