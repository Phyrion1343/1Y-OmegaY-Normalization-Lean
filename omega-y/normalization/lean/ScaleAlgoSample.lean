import ScaleAlgoSelect

/-!
Pull back all bits with exact preimages. A defect means an actual bit extends beyond what the exact samples cover.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
local notation "μ" => push a d
local notation "π" => pull a d
variable {peak' : Peak A x K y}
def sample (C : Col) (a d : Nat) : Col :=
  let U := Std.HashSet.ofList C
  let b := C.map (fun p => (p.1.map (pull a d),pull a d p.2))
  distinct (b.filter fun p => decide ((p.1.map (push a d),push a d p.2) ∈ U))

def defect (C E : Col) (a d i : Nat) :=
  ∃ p ∈ C, pull a d p.2 = i ∧ ¬∃ q ∈ E, q.2 = i ∧ p.1 ≤ q.1.map (push a d)

def backMax (E : Col) (a d i : ℕ) :=
  ((E.filter fun q => decide (q.2 = i)).map fun q => q.1.map (push a d)).max?

theorem backMax_above (E : Col) (a d i : ℕ) (k : Addr) :
    (∃ h ∈ backMax E a d i, k ≤ h) ↔
      ∃ q ∈ E, q.2 = i ∧ k ≤ q.1.map (push a d) := by
  let L := (E.filter fun q => decide (q.2 = i)).map fun q => q.1.map (push a d)
  constructor
  · rintro ⟨h,m,b⟩
    have v : L.max? = some h := m
    obtain ⟨p,t,rfl⟩ := List.mem_map.mp (List.max?_mem v)
    simp only [List.mem_filter,decide_eq_true_eq] at t
    exact ⟨p,t.1,t.2,b⟩
  rintro ⟨q,v,e,t⟩
  have f : q.1.map (push a d) ∈ L := List.mem_map.mpr ⟨q,List.mem_filter.mpr
    ⟨v,decide_eq_true e⟩,rfl⟩
  rcases h : L.max? with _|k
  · rw [List.max?_eq_none_iff.mp h] at f
    contradiction
  exact ⟨k,h,t.trans ((List.max?_eq_some_iff.mp h).2 _ f)⟩

def hasDefect (C E : Col) (a d i : Nat) : Bool :=
  let L := backMax E a d i
  C.any fun p => decide (pull a d p.2 = i ∧ ¬∃ h ∈ L, p.1 ≤ h)

theorem hasDefect_iff (C E : Col) (a d i : Nat) :
    hasDefect C E a d i = true ↔ defect C E a d i := by
  simp only [hasDefect,List.any_eq_true,decide_eq_true_eq,backMax_above,defect]

instance (C E : Col) (a d i : Nat) : Decidable (defect C E a d i) :=
  decidable_of_iff _ (hasDefect_iff C E a d i)

def project (M : Mat) (a d x : ℕ) : Col :=
  let C := M (x+d)
  let E := sample C a d
  let j := last x (defect C E a d)
  if j < x then lead M j (nextKey M j E) E else E

theorem pull_addr (a d : ℕ) (k : Addr) : (k.map (push a d)).map (pull a d) = k := by
  rw [Addr.map_map,show pull a d ∘ push a d = id from funext fun j => pull_push _ _ j,Addr.map_id]

theorem mem_sample :
    (k,i) ∈ sample C a d ↔ (k.map (push a d),push a d i) ∈ C := by
  rw [sample,in_distinct]
  constructor
  · intro h
    exact in_set.mp (of_decide_eq_true (List.mem_filter.mp h).2)
  intro h
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,h,by dsimp only;rw [pull_addr,pull_push]⟩,
    decide_eq_true (in_set.mpr h)⟩

theorem no_defect (r : Reads X (x+d) C) (_l : i < x)
    (u : ∀ ⦃g t⦄, π t = i → X g t (x+d) → ∃ h, A h i x ∧ g ≤ h.map (μ))
    (m : ∀ ⦃h⦄, A h i x → X (h.map (μ)) (μ i) (x+d)) :
    ¬defect C (sample C a d) a d i := by
  rintro ⟨⟨g,t⟩,p,e,v⟩
  obtain ⟨h,b,w⟩ := u e (r.mp p)
  exact v ⟨(h,i),mem_sample.mpr (r.mpr (m b)),rfl,w⟩

theorem sample_all (s : Slice peak' X D Y a d) (r : Reads X (x+d) C)
    (h : X (K.map (μ)) (μ y) (x+d)) :
    Reads A x (sample C a d) ∧ ∀ i < x, ¬defect C (sample C a d) a d i := by
  have f := s.exact_hit h
  have u : Reads A x (sample C a d) := by
    intro k i
    rw [mem_sample,r.mem,← s.fx,f.base (Nat.lt_succ_self _)]
  refine ⟨u,fun i l => no_defect (A:=A) r l ?_ ?_⟩
  · intro k t e b
    subst i
    rw [← s.fx] at b
    exact (f.back (Nat.lt_succ_self _) l (Group.pushPull _ _ _) b).2
  intro h z
  rw [← s.fx]
  exact f.carry (Nat.lt_succ_self _) z

theorem no_later_defect (s : Slice peak' X D Y a d) (r : Reads X (x+d) C)
    (l : y < i) (u : i < x) : ¬defect C (sample C a d) a d i := by
  apply no_defect (A:=A) r u
  · intro k t e b
    subst i
    have f : Group (μ) (π t) t := Group.pushPull _ _ _
    have z := s.upper (f.low l).le b
    rw [← s.fx] at z
    exact (s.ceil.back (Nat.lt_succ_self _) u f z).2
  intro h z
  exact s.image l.le ((peak'.far_iff l).mpr z)

theorem sample_le (s : Slice peak' X D Y a d) (r : Reads X (x+d) C)
    (l : y ≤ i) (b : (k,i) ∈ sample C a d) : A k i x := by
  have z := s.upper ((pushMono _ _).monotone l) (r.mp (mem_sample.mp b))
  rw [← s.fx] at z
  exact s.ceil.reflect (Nat.lt_succ_self _) z

theorem sample_right (s : Slice peak' X D Y a d) (r : Reads X (x+d) C)
    (l : y < i) : (k,i) ∈ sample C a d ↔ A k i x :=
  ⟨sample_le s r l.le,fun z => mem_sample.mpr (r.mpr (s.image l.le ((peak'.far_iff l).mpr z)))⟩

theorem sample_mid (s : Slice peak' X D Y a d) (r : Reads X (x+d) C)
    (h : ¬X (K.map (μ)) (μ y) (x+d)) :
    (k,y) ∈ sample C a d ↔ peak'.down k y x := by
  refine ⟨fun b => peak'.persist (sample_le s r le_rfl b) ?_,
    fun v => mem_sample.mpr (r.mpr (s.image le_rfl v))⟩
  rintro ⟨_,rfl⟩
  exact h (r.mp (mem_sample.mp b))

end Machine

end OmegaY.Normalization.Scale
#print axioms OmegaY.Normalization.Scale.Machine.hasDefect_iff
