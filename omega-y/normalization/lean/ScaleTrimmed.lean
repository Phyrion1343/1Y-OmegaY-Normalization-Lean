import ScaleSplitStrength

/-!
What survives at endpoints strictly beyond the split anchor. An omitted address rounds to exactly the old maximum.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

theorem Peak.before (b : Peak A t K y) (l : i < y) :
    A k i t ↔ A k i y ∧ k ≤ K := by
  constructor
  · intro v
    exact ⟨(branch b.bit l (b.high v).1).mp v,(b.high v).1⟩
  rintro ⟨e,g⟩
  exact (branch b.bit l g).mpr e

/-- Moving the highest endpoint with its unmodified prefix. -/
structure Trimmed (X Y : Table) (a x : ℕ) (K : Addr) (y : ℕ) (L : Addr) (z : ℕ) : Prop where
  pre : Same X Y (x+1)
  top : Peak X (x+1) L z
  below : AtMost X Y (x+1)
  right : ∀ ⦃k i⦄, a < i → X k i (x+1) → Y k i (x+1)
  missing : ∀ ⦃k i⦄, a < i → Y k i (x+1) → ¬X k i (x+1) →
    Round (push a 1) k K ∧ i ≤ push a 1 y ∧
    ((K.q = a ∧ K.deg = 0 ∧ X K a (a+1) ∧ L = K ∧ K < k) ∨
     (i = a+1 ∧ y = a ∧ z = a))

namespace Slice
variable {p' : Peak F x K y} {b' : Peak X (x+1) L z}

theorem cap_bound (v : Slice p' X Z Y a 1) :
    Peak Y (x+1) (K.map (μ)) (μ y) := by
  have e := v.ceil.peak (Single.push v.cut _) p'
  rwa [v.fx] at e

theorem same_after (v : Slice p' X Z Y a 1)
    (l : μ y < i) : X k i (x+1) ↔ Y k i (x+1) :=
  (v.right l).symm.trans (v.interval.right l)

theorem cap_same (v : Slice p' X Z Y a 1) (b : Peak X (x+1) L (μ y))
    (f : L = K.map (μ) ∨ (L = K ∧ K.q = a ∧ K.deg = 0 ∧ X K a (a+1))) :
    Trimmed X Y a x K y L (μ y) := by
  have w := v.cap_bound
  have n : L ≤ K.map (μ) := f.elim (fun z => z.le)
    (fun t => t.1.trans_le (map_up v.ceil.strict _))
  refine ⟨v.end',b,v.below,?_,?_⟩
  · intro g i _ u
    rcases lt_or_ge i (μ y) with l|l
    · rw [b.before l] at u
      exact (w.before l).mpr ⟨(v.end' b.left).mp u.1,u.2.trans n⟩
    exact v.upper l u
  intro g i _ u j
  have r : i ≤ μ y := le_of_not_gt (fun z => j ((v.same_after z).mpr u))
  have s : L < g := by
    by_contra! e
    apply j
    rcases r.eq_or_lt with rfl|l
    · exact Table.lower b.bit ((v.end'.loc b.left).mpr (loc u)) e
    exact (b.before l).mpr ⟨(v.end' b.left).mpr ((w.before l).mp u).1,e⟩
  have k := (w.high u).1
  obtain ⟨rfl,h,g',t⟩ := f.resolve_left fun m => s.not_ge (k.trans_eq m.symm)
  exact ⟨⟨valid p'.bit,k,fun y' e =>
    ((round_start (valid p'.bit) (Table.pos p'.bit) h g' (Nat.zero_lt_succ 0)).least y' e).trans s,
    fun _ => ⟨Table.pos p'.bit,g'⟩⟩,r,.inl ⟨h,g',t,rfl,s⟩⟩

theorem cap_early {p : Peak F x K a} (v : Slice p X Z Y a 1)
    (b : Peak X (x+1) L a) :
    Trimmed X Y a x K a L a := by
  refine ⟨v.end',b,v.below,?_,?_⟩
  · intro k i l u
    exact v.upper (by rw [push_at];exact l) u
  intro k i l u m
  have z : i ≤ μ a := le_of_not_gt fun j => m ((v.same_after j).mpr u)
  have eq : i = a+1 := z.trans_eq (push_at _ _) |>.antisymm l
  subst i
  refine ⟨?_,z,.inr ⟨rfl,rfl,rfl⟩⟩
  have c : ¬Z k (a+1) (x+1) := fun q => m (v.lower (push_at a 1).le q)
  rw [← push_at] at u c
  have p' := (v.cap_bound.high u).1
  obtain ⟨g,w,r⟩ := v.ceil.round (Nat.lt_succ_of_lt p.left) (loc u)
  rcases ((r.iff_le v.ceil.strict (valid p.bit)).mp p').eq_or_lt with rfl|l'
  · exact r
  apply False.elim
  rw [← v.fx] at c
  exact c ((v.floor.member (Nat.lt_succ_self _) p.left (Group.last v.ceil.strict a)).mpr
    ⟨.self (((v.start.trans v.end').loc v.fy).mpr (loc u)),g,p.edge_iff.mpr ⟨w,l'⟩,r.cap⟩)
end Slice

end Table

end OmegaY.Normalization.Scale
