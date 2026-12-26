import ScaleAlgoWalk

/-!
Available addresses, in order. The final block consists of freely appended single letters. Every bit in that block has unit weight.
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
def menu (C : Col) (i : Nat) : List Addr :=
  ((Std.HashSet.ofList (slots C i 0)).toList.mergeSort (fun k h => decide (k ≤ h)))

def optionsAt (C : Col) (i n : Nat) := menu C i ++ heads i n

theorem mem_menu : k ∈ menu C i ↔ k ∈ slots C i 0 := by
  simp only [menu,List.mem_mergeSort,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem]

theorem menu_sorted (C : Col) (i : ℕ) : (menu C i).Pairwise (· < ·) := by
  let L := (Std.HashSet.ofList (slots C i 0)).toList
  let f := fun k h : Addr => decide (k ≤ h)
  have s := List.pairwise_mergeSort (le:=f)
    (by simp only [f,decide_eq_true_eq];exact fun _ _ _ => le_trans)
    (by simp only [f,Bool.or_eq_true,decide_eq_true_eq];exact le_total) L
  have u : L.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact Std.HashSet.distinct_toList.imp fun {x y} b e => by subst x;simp at b
  have t := (List.mergeSort_perm L f).nodup_iff.mpr u
  exact (s.and (List.nodup_iff_pairwise_ne.mp t)).imp
    fun b => (of_decide_eq_true b.1).lt_of_ne b.2

theorem bit_head (s' : A k j i) (d : Nat) : k < Addr.sky.tip i d := by
  apply Addr.lt_tip (valid s') _ (Addr.lt_sky (pos s'))
  rw [Addr.size_eq (pos s')]
  exact Nat.succ_le_of_lt ((loc s').root.trans_lt (Table.lt s'))

theorem menu_lt (r : Reads A i C) (g : k ∈ menu C i) (d : Nat) :
    k < Addr.sky.tip i d := by
  have e := (mem_menu.mp g)
  rw [slots,List.range_zero,List.map_nil,List.nil_append] at e
  rcases List.mem_append.mp e with h|h
  · exact bit_head ((actual_iff r).mp h) d
  obtain ⟨P,l,t⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp t
  exact (Addr.tip_lt P i a).trans (bit_head ((actual_iff r).mp l) d)

theorem options_sorted (r : Reads A i C) (n : Nat) :
    (optionsAt C i n).Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨menu_sorted _ _,List.pairwise_map.mpr ?_,?_⟩
  · exact List.pairwise_lt_range.imp fun l => Addr.tip_right _ _ l
  intro k e t f
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp f
  exact menu_lt r e d

theorem mem_options : k ∈ optionsAt C i n ↔ k ∈ slots C i n := by
  simp only [optionsAt,List.mem_append,mem_menu,heads,slots,List.range_zero,
    List.map_nil,List.nil_append]
  tauto

theorem head_weight (u : Shows A M n) (z : satisfies M n P') (l : i < n) (d : ℕ) :
    P' (.tip .sky i d,i) = 1 := by
  have e : ((M i).toFinset.filter fun p => Addr.sky.tip i d < p.1) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨k,j⟩ v
    obtain ⟨t,b⟩ := mem_filter.mp v
    exact (bit_head ((u l).mp (List.mem_toFinset.mp t)) d).not_gt b
  rw [z l,e,sum_empty,add_zero]

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.options_sorted
#print axioms OmegaY.Normalization.Scale.Machine.head_weight
