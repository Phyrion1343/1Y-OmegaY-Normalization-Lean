import ScaleWalk

/-!
Cuts across a suffix. Only a single coordinate can be used across a cut, with a specified bound on the row address.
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
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
/-- A cut beyond which no reference returns to (r,c), and references
to r have extraction level at most K. This is (12) in bit form. -/
structure Cap (S : Table) (r : ℕ) (K : Addr) (c : ℕ) : Prop where
  valid : r < c
  check : ∀ {k i j}, c ≤ j → r ≤ i → i < c → S k i j → i = r ∧ k ≤ K

namespace Cap
theorem root_side (h : Cap S r K c) (l : c ≤ x) (p : Peak S x L y) :
    y ≤ r ∨ c ≤ y := by
  by_cases a : r ≤ y
  · rcases Nat.lt_or_ge y c with b|b
    · exact .inl (Nat.le_of_eq (h.check l a b p.bit).1)
    · exact .inr b
  · omega

theorem down (h : Cap S r K c) (u : c ≤ x) (p : Peak S x L y) :
    Cap p.down r K c := by
  refine ⟨h.valid,?_⟩
  intro k i j jc ri ic b
  have := bound b
  rw [p.down_n] at this
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ this) with e|e
  · subst j
    rcases Nat.lt_or_ge i y with l|l
    · exact h.check ((h.root_side u p).resolve_left (by omega)) ri ic ((p.left_iff l).mp b)
    · exact h.check u ri ic ((p.right_iff l).mp b).1
  · exact h.check jc ri ic ((p.down_same e).mp b)

theorem copied (h : Cap S r K c) (u : c ≤ x) (p : Peak S x L y)
    (t : Same T p.down (x+1)) (z : Slide B T y (x-y) (x+d+1))
    (w : T.n = x+d+(x-y)+1) (v : c ≤ y → Cap B r K c) : Cap T r K c := by
  have a := h.down u p
  refine ⟨h.valid,?_⟩
  intro k i j jc ri ic b
  rcases Nat.lt_or_ge j (x+1) with l|l
  · exact a.check jc ri ic ((t l).mp b)
  have h' := bound b
  have yx := p.left
  have yj : y < j-(x-y) := by omega
  have ji : j-(x-y) < x+d+1 := by omega
  rcases h.root_side u p with b'|b'
  · rw [show j = push y (x-y) (j-(x-y)) by rw [push_right (Nat.le_of_lt yj)];omega] at b
    have s := Slide.middle z ji yj (Nat.le_trans b' ri) (by omega : i < y+(x-y)) b
    rw [Nat.add_sub_of_le (Nat.le_of_lt yx)] at s
    exact a.check u ri ic ((t (Nat.lt_succ_self _)).mp s)
  · have t' := Slide.early (h:=k) z ji (by omega : i < y)
    rw [push_right yj.le,Nat.sub_add_cancel (by omega : x-y ≤ j)] at t'
    exact (v b').check (by omega) ri ic (t'.mp b)

theorem virt (h : Cap S r K c) (u : c ≤ x) {p : Peak S x L y}
    (t : Virtual p T) : Cap T r K c :=
  h.copied (d:=0) u p t.start t.packed t.width (fun _ => h)

theorem inserted (h : Cap S r K c) (u : c ≤ m) (s : Ins S T m d)
    (privateCap : ∀ {k i j}, m ≤ j → j < m+d → r ≤ i → i < c →
      T k i j → i = r ∧ k ≤ K) : Cap T r K c := by
  refine ⟨h.valid,?_⟩
  intro k i j jc ri ic b
  rcases Nat.lt_or_ge j m with l|l
  · exact h.check jc ri ic ((s.same l).mp b)
  rcases Nat.lt_or_ge j (m+d) with t|t
  · exact privateCap l t ri ic b
  have s' := s.width
  have := bound b
  have a := Slide.early (h:=k) s.slide (by omega : j-d < S.n) (by omega : i < m)
  rw [push_right (by omega : m ≤ j-d),Nat.sub_add_cancel (by omega : d ≤ j)] at a
  exact h.check (by omega) ri ic (a.mp b)

theorem mapped (h : Cap S r K c) (s : Rebase S T f m) (l : Linear f r) :
    Cap T (f r) (K.map f) (f c) := by
  refine ⟨s.mono h.valid,?_⟩
  intro k i j jc ri ic b
  have rj := Nat.le_trans (s.mono.monotone (Nat.le_of_lt h.valid)) jc
  have ei := l.back ri
  have ej := l.back rj
  rw [← ei,← ej] at b
  rw [← ei] at ri ic
  rw [← ej] at jc
  have e : r+(i-f r) < r+(j-f r) := s.mono.lt_iff_lt.mp (lt b)
  obtain ⟨_,u,a,v⟩ := s.packed.back (s.below (bound b)) e (Group.last s.mono _) b
  obtain ⟨t,p⟩ := h.check (s.mono.le_iff_le.mp jc) (s.mono.le_iff_le.mp ri)
    (s.mono.lt_iff_lt.mp ic) a
  exact ⟨ei.symm.trans (congrArg f t),v.trans ((Addr.strict s.mono).monotone p)⟩

end Cap

end Table

end OmegaY.Normalization.Scale
