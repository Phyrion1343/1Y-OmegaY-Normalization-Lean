import ScaleTermination
import AlgoSearch

/-!
An executable finite column stores exactly the true bits, with no dimension bound or limit-address sentinel.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

deriving instance DecidableEq, Hashable for Addr

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
abbrev Bit := Addr × ℕ
abbrev Col := List Bit
abbrev Mat := ℕ → Col

def Reads (A : Table) (j : Nat) (C : Col) : Prop :=
  ∀ ⦃k i⦄, (k,i) ∈ C ↔ A k i j
def Shows (A : Table) (M : Mat) (n : Nat) : Prop :=
  ∀ ⦃j⦄, j < n → Reads A j (M j)

structure Sheet where
  n : Nat
  cols : Mat

structure Records (A : Table) (R : Sheet) : Prop where
  len : R.n = A.n
  shows : Shows A R.cols A.n

variable {C E C' : Col} {M M' O : Mat}

theorem Reads.mem (u : Reads A x C) : (k,i) ∈ C ↔ A k i x := u (k:=k) (i:=i)
theorem Reads.mp (u : Reads A x C) (s : (k,i) ∈ C) : A k i x := u.mem.mp s
theorem Reads.mpr (u : Reads A x C) (s : A k i x) : (k,i) ∈ C := u.mem.mpr s

theorem Reads.change (u : Reads A j C) (v : Same B A n) (l : j < n) :
    Reads B j C := fun ⦃_ _⦄ => u.trans (v l).symm

theorem Shows.change (u : Shows A M m) (v : Same B A n) (l : x ≤ m) (b : x ≤ n) :
    Shows B M x := fun ⦃_⦄ j => (u (j.trans_le l)).change v (j.trans_le b)

theorem Shows.restrict (u : Shows A M m) (l : n ≤ m) :
    Shows A M n := fun ⦃_⦄ j => u (j.trans_le l)

def setAt (M : Mat) (j : ℕ) (C : Col) : Mat := fun t => if t = j then C else M t

theorem Shows.add (u : Shows A M m) (v : Reads A m C) :
    Shows A (setAt M m C) (m+1) := by
  intro j l
  unfold setAt
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|l
  · rw [if_pos rfl];exact v
  rw [if_neg l.ne];exact u l

theorem Reads.none (u : Blank A i) : Reads A i [] :=
  fun ⦃_ _⦄ => iff_of_false (by simp) (fun v => u v)

theorem Reads.matching (u : Reads A j C) (v : Reads B j C) (n : Nat) :
    Match A j B j n := fun ⦃_ _⦄ _ => u.mem.symm.trans v.mem

def distinct (C : Col) : Col := (Std.HashSet.ofList C).toList

theorem in_set {p : Bit} {C : Col} : p ∈ Std.HashSet.ofList C ↔ p ∈ C :=
  Std.HashSet.mem_ofList.trans List.contains_iff_mem

theorem in_distinct {p : Bit} {C : Col} : p ∈ distinct C ↔ p ∈ C :=
  Std.HashSet.mem_toList.trans in_set

theorem distinct_nodup (C : Col) : (distinct C).Nodup := by
  rw [distinct,List.nodup_iff_pairwise_ne]
  exact (Std.HashSet.distinct_toList).imp fun {x y} b e => by subst x;simp at b

def dom (C E : Col) (i : ℕ) : Prop :=
  ∀ p ∈ C, p.2 < i → p ∉ E → ∃ t ∈ E, p.2 < t.2 ∧ t.2 < i ∧ t ∉ C

def residual (E : Col) (T : Std.HashSet Bit) (i : Nat) :=
  ((E.filter fun t => decide (t.2 < i ∧ t ∉ T)).map Prod.snd).max?

def dominates (C E : Col) (i : Nat) : Bool :=
  let D := residual E (Std.HashSet.ofList C) i
  let T := Std.HashSet.ofList E
  C.all fun p => decide (p.2 < i → p ∉ T → ∃ j ∈ D, p.2 < j)

theorem residual_above (C E : Col) (i : Nat) (r : Nat) :
    (∃ j ∈ residual E (Std.HashSet.ofList C) i, r < j) ↔
      ∃ t ∈ E, r < t.2 ∧ t.2 < i ∧ t ∉ C := by
  let L := (E.filter fun t => decide (t.2 < i ∧ t ∉ Std.HashSet.ofList C)).map Prod.snd
  constructor
  · rintro ⟨j,m,b⟩
    have h : L.max? = some j := m
    obtain ⟨p,v,rfl⟩ := List.mem_map.mp (List.max?_mem h)
    simp only [List.mem_filter,decide_eq_true_eq,in_set] at v
    exact ⟨p,v.1,b,v.2⟩
  rintro ⟨p,v,b,c,e⟩
  have f : p.2 ∈ L := List.mem_map.mpr ⟨p,List.mem_filter.mpr
    ⟨v,decide_eq_true ⟨c,mt in_set.mp e⟩⟩,rfl⟩
  rcases h : L.max? with _|j
  · rw [List.max?_eq_none_iff.mp h] at f
    contradiction
  exact ⟨j,h,b.trans_le ((List.max?_eq_some_iff.mp h).2 p.2 f)⟩

theorem dominates_iff (C E : Col) (i : Nat) :
    dominates C E i = true ↔ dom C E i := by
  simp only [dominates,List.all_eq_true,decide_eq_true_eq,in_set,residual_above,dom]

instance (C E : Col) (i : ℕ) : Decidable (dom C E i) :=
  decidable_of_iff _ (dominates_iff C E i)

def agree (C E : Col) (i : ℕ) := dom C E i ∧ dom E C i
instance (C E : Col) (i : ℕ) : Decidable (agree C E i) := by unfold agree;infer_instance

theorem dom_iff (u : Reads A x C) (v : Reads B y E) :
    dom C E i ↔ Dom (col A x) (col B y) i := by
  constructor
  · intro h r k l e f
    obtain ⟨⟨q,t⟩,m,a,b,c⟩ := h (k,r) (u.mpr e) l (mt v.mp f)
    exact ⟨t,q,a,b,v.mp m,mt u.mpr c⟩
  rintro h ⟨k,r⟩ m l e
  obtain ⟨t,q,a,b,c,d⟩ := h l (u.mp m) (mt v.mpr e)
  exact ⟨(q,t),v.mpr c,a,b,mt u.mp d⟩

theorem agree_iff (u : Reads A x C) (v : Reads B y E) :
    agree C E i ↔ Match A x B y i := by
  rw [agree,dom_iff u v,dom_iff v u]
  exact ⟨fun h => h.1.antisymm h.2,fun h => ⟨h.dom,h.symm.dom⟩⟩

theorem dom_self (C : Col) (i : ℕ) : dom C C i :=
  fun _ m _ q => (q m).elim

def top (C : Col) : Addr := (C.map Prod.fst).max?.getD .sky
def peak (C : Col) (x : ℕ) := last x (fun i => (top C,i) ∈ C)

theorem top_eq (u : Reads A x C) (p : Peak A x k a) : top C = k := by
  have e : (C.map Prod.fst).max? = some k := by
    refine List.max?_eq_some_iff.mpr ⟨List.mem_map.mpr ⟨_,u.mpr p.bit,rfl⟩,?_⟩
    intro b y
    obtain ⟨⟨q,i⟩,z,rfl⟩ := List.mem_map.mp y
    exact (p.high (u.mp z)).1
  rw [top,e];rfl

theorem peak_eq (u : Reads A x C) (p : Peak A x k a) : peak C x = a := by
  rw [peak,top_eq u p]
  exact last_eq p.left (u.mpr p.bit) (fun _ l _ b => l.not_ge ((p.high (u.mp b)).2 rfl))

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.dom_iff
#print axioms OmegaY.Normalization.Scale.Machine.top_eq
#print axioms OmegaY.Normalization.Scale.Machine.in_distinct
#print axioms OmegaY.Normalization.Scale.Machine.distinct_nodup
#print axioms OmegaY.Normalization.Scale.Machine.dominates_iff
