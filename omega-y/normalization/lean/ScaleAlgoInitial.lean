import ScaleAlgoMenu

/-!
At one source, the selected addresses form an initial segment. Every bit from that source is visible in a sufficiently large finite menu.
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
variable {P' V' : Weights}
open Finset
variable {L' J' G' : List Addr}
theorem initial_segment (r : List Addr) (p : Addr → Prop) (e : r.Pairwise (· < ·))
    (g : ∀ j ∈ r, ∀ k ∈ r, j < k → p k → p j) :
    ∃ L W, r = L ++ W ∧ ∀ h, h ∈ L ↔ h ∈ r ∧ p h := by
  induction r with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons a r ih =>
    obtain ⟨m,b⟩ := List.pairwise_cons.mp e
    by_cases t : p a
    · obtain ⟨L,W,h,y⟩ := ih b (fun j l k q => g j (List.mem_cons_of_mem a l)
        k (List.mem_cons_of_mem a q))
      refine ⟨a::L,W,congrArg (List.cons a) h,?_⟩
      intro k
      rw [List.mem_cons,y,List.mem_cons]
      by_cases w : k = a
      · subst k;tauto
      tauto
    refine ⟨[],a::r,rfl,fun k => iff_of_false (by simp) ?_⟩
    rintro ⟨s,x⟩
    rcases List.mem_cons.mp s with rfl|q
    · exact t x
    exact t (g a List.mem_cons_self k (List.mem_cons_of_mem a q) (m _ q) x)

theorem fiber_initial (u : Reads A i E) (v : Reads A x C) (w : roof C ≤ n) :
    ∃ L W, optionsAt E i n = L ++ W ∧ ∀ h, h ∈ L ↔ (h,i) ∈ C := by
  have l : ∀ h, (h,i) ∈ C → h ∈ optionsAt E i n := by
    intro h e
    refine mem_options.mpr (slots_mem u (loc (v.mp e)) ?_)
    rintro d rfl
    have t := (roof_bound e).trans w
    rw [Addr.height_first] at t
    exact t
  have m : ∀ h ∈ optionsAt E i n, ∀ k ∈ optionsAt E i n, h < k →
      (k,i) ∈ C → (h,i) ∈ C := by
    intro h r k _ b t
    exact v.mpr (lower (v.mp t) (slots_loc u (mem_options.mp r)) b.le)
  obtain ⟨L,W,e,f⟩ := initial_segment _ _ (options_sorted u n) m
  exact ⟨L,W,e,fun h => (f h).trans (and_iff_right_of_imp (l _))⟩

def tag (i : Nat) (L : List Addr) : Col := L.map fun k => (k,i)

theorem mem_tag : (h,j) ∈ tag i L' ↔ h ∈ L' ∧ j = i := by
  simp [tag,eq_comm]

theorem fiber_eq (w : ∀ h, h ∈ L' ↔ (h,i) ∈ C) :
    fiber C i = (tag i L').toFinset := by
  ext ⟨k,j⟩
  rw [mem_fiber,List.mem_toFinset,mem_tag]
  exact and_congr_left (by rintro rfl;exact (w _).symm)

theorem cost_eq (P : Weights) (i : Nat) (r : L'.Pairwise (· < ·)) :
    (tag i L').toFinset.sum P = (L'.map (fun h => P (h,i))).sum := by
  have t : (tag i L').Nodup :=
    r.nodup.map (show Function.Injective (fun k : Addr => (k,i)) from
      fun _ _ e => (Prod.mk.inj e).1)
  rw [List.sum_toFinset _ t]
  simp only [tag,List.map_map,Function.comp_def]

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.fiber_initial
