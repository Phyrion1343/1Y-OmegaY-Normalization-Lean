import ScaleAlgoBits

/-!
Enumerating the available addresses below a given cut. Only the one-letter free addresses need an external bound.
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
def actualKeys (C : Col) : List Addr :=
  (C.filter fun z => decide (z.2 = z.1.q)).map Prod.fst

theorem actual_iff (u : Reads A i C) : k ∈ actualKeys C ↔ A k k.q i := by
  constructor
  · intro e
    obtain ⟨⟨j,p⟩,f,rfl⟩ := List.mem_map.mp e
    obtain ⟨x,t⟩ := List.mem_filter.mp f
    obtain rfl : p = j.q := of_decide_eq_true t
    exact u.mp x
  intro e
  exact List.mem_map.mpr ⟨(k,k.q),List.mem_filter.mpr ⟨u.mpr e,decide_eq_true rfl⟩,rfl⟩

def slots (C : Col) (i n : ℕ) : List Addr :=
  let J := actualKeys C
  (List.range n).map (Addr.sky.tip i) ++
    (J ++ J.flatMap fun k => (List.range k.deg).map (k.tip i))

theorem slots_loc (u : Reads A i C) (l : k ∈ slots C i n) : Loc A i k := by
  rcases List.mem_append.mp l with t|t
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    exact Loc.head _ _ _
  rcases List.mem_append.mp t with v|v
  · exact Loc.of_bit ((actual_iff u).mp v)
  obtain ⟨P,m,y⟩ := List.mem_flatMap.mp v
  obtain ⟨j,z,rfl⟩ := List.mem_map.mp y
  have b := (actual_iff u).mp m
  exact Loc.after b ((Addr.permits_iff (pos b)).mpr (List.mem_range.mp z))

theorem slots_mem (u : Reads A i C) (g : Loc A i k)
    (v : ∀ d, k = Addr.sky.tip i d → d < n) : k ∈ slots C i n := by
  rcases g.atCol with b|⟨P,d,rfl,z⟩
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ((actual_iff u).mpr b))))
  rcases z with rfl|p
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨d,List.mem_range.mpr (v d rfl),rfl⟩))
  have b := (Addr.permits_iff (pos p)).mp g.valid.2.2
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨P,(actual_iff u).mpr p,List.mem_map.mpr ⟨d,List.mem_range.mpr b,rfl⟩⟩))))

def through (C : Col) (i : ℕ) (h : Addr) : Col :=
  ((slots C i h.height).filter fun k => decide (k ≤ h)).map fun k => (k,i)

theorem through_iff (u : Reads A i C) (s : Loc A i h) :
    (k,j) ∈ through C i h ↔ i = j ∧ Loc A i k ∧ k ≤ h := by
  constructor
  · intro e
    obtain ⟨g,m,t⟩ := List.mem_map.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    obtain ⟨z,b⟩ := List.mem_filter.mp m
    exact ⟨rfl,slots_loc u z,of_decide_eq_true b⟩
  rintro ⟨rfl,z,b⟩
  refine List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨slots_mem u z ?_,decide_eq_true b⟩,rfl⟩
  rintro d rfl
  exact Addr.first_upper s.valid s.pos s.root b

def roof : Col → Nat
  | [] => 0
  | (h,_)::r => max h.height (roof r)

theorem roof_bound (b : (k,i) ∈ C) : k.height ≤ roof C := by
  induction C with
  | nil => simp at b
  | cons a r ih =>
    rcases List.mem_cons.mp b with rfl|e
    · exact le_max_left _ _
    exact le_trans (ih e) (le_max_right _ _)

def nextKey (M : Mat) (i : ℕ) (C : Col) : Addr :=
  let T := Std.HashSet.ofList C
  ((slots (M i) i (roof C+1)).filter (fun k => decide ((k,i) ∉ T))).min?.getD .sky

theorem next_spec (M : Mat) (i : ℕ) (C : Col) : nextKey M i C =
    ((slots (M i) i (roof C+1)).filter (fun k => decide ((k,i) ∉ C))).min?.getD .sky := by
  have e : (fun k => decide ((k,i) ∉ Std.HashSet.ofList C)) =
      (fun k => decide ((k,i) ∉ C)) := by
    funext k
    simp only [in_set]
  simp only [nextKey,e]

theorem next_eq (p : Peak A x k i) (m : Reads A i E)
    (e : Reads p.down x C) :
    ((slots E i (roof C+1)).filter (fun g => decide ((g,i) ∉ C))).min? = some k := by
  have s := loc p.bit
  have z : ∀ d, k = Addr.sky.tip i d → d < roof C+1 := by
    rintro d rfl
    by_contra! h
    have v : Addr.sky.tip i (roof C) < Addr.sky.tip i d :=
      (Addr.tip_mono _ _ (Nat.le_of_succ_le h)).lt_of_ne (by simp;omega)
    have l := roof_bound (e.mpr (p.edge_iff.mpr ⟨Loc.head _ _ _,v⟩))
    rw [Addr.height_first] at l;omega
  apply List.min?_eq_some_iff.mpr
  refine ⟨List.mem_filter.mpr ⟨slots_mem m s z,decide_eq_true ?_⟩,?_⟩
  · exact fun b => (lt_irrefl k) (p.edge_iff.mp (e.mp b)).2
  intro g t
  obtain ⟨a,b⟩ := List.mem_filter.mp t
  exact le_of_not_gt fun l =>
    (of_decide_eq_true b) (e.mpr (p.edge_iff.mpr ⟨slots_loc m a,l⟩))

theorem raised_label (p : Peak A x k i) (u : Shows A M x) (b : Reads p.down x C) :
    nextKey M i C = k := by rw [next_spec,next_eq p (u p.left) b];rfl

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.through_iff
#print axioms OmegaY.Normalization.Scale.Machine.raised_label
#print axioms OmegaY.Normalization.Scale.Machine.next_spec
