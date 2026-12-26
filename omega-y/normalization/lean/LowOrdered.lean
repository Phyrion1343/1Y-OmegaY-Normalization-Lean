import LowCeiling

/-!
# The ω² cut of every native mountain is ordered

We are free to enlarge the last digit beyond the cut. A high top has
invisible decrement, and a short top has exactly the 1-Y decrement.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical
variable {A B : Mountain} {a b : Row} {k q i j t m : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {front w : List Nat} {last : Nat}
open OneY.Normalization (Table)

theorem initial_shared (h : build front = .ok A) (z : build (front ++ w) = .ok B) :
    Shared A B front.length :=
  fun _ l => build_common_prefix (show build (front ++ []) = .ok A by simpa) z l

theorem bottom_num (h : build (front ++ [last]) = .ok A) (n : (F).Normal)
    {x : Fin (F).width} (e : x.val = front.length) :
    (F).value (bottom n x) = last := by
  have t : ref (bottom n x) = ⟨front.length,1⟩ := by simp [ref,bottom,e]
  have g := build_last_bottom_read h
  rw [← t,cellAt_of_frame_node] at g
  exact congrArg Cell.value (Except.ok.inj g)

theorem shared_num (s : Shared A B m) (n : (F).Normal) (z : (G).Normal)
    {x : Fin (F).width} {y : Fin (G).width} (e : x.val = y.val) (l : x.val < m) :
    (F).value (bottom n x) = (G).value (bottom z y) := by
  have t : ref (bottom n x) = ref (bottom z y) := by simp [ref,bottom,e]
  have g := cellAt_eq_of_column_eq (ref:=ref (bottom n x)) (s _ l)
  rw [cellAt_of_frame_node,t,cellAt_of_frame_node] at g
  exact congrArg Cell.value (Except.ok.inj g)

theorem length_eq (s : Shared A B m) {x : Fin (F).width} {y : Fin (G).width}
    (e : x.val = y.val) (l : x.val < m) : (F).length x = (G).length y := by
  have a := s _ l
  rw [Array.getElem?_eq_getElem x.isLt] at a
  have b := Array.getElem?_eq_getElem (xs:=B) y.isLt
  exact congrArg Array.size (Option.some.inj (a.trans ((congrArg (fun t => B[t]?) e).trans b)))

theorem legal_add (h : Legal front) (r : 0 < front.length) (l : 0 < last) :
    Legal (front ++ [last]) := by
  rcases h with rfl|⟨w,rfl,e⟩
  · simp at r
  refine .inr ⟨w ++ [last],rfl,?_⟩
  intro i hi
  simp at hi
  exact hi.elim (e i) (fun z => z.symm ▸ l)

theorem large_order (h : build front = .ok A)
    (o : (board (build_normal_of_success h)).Ordered)
    (r : 0 < front.length) (k : Nat) :
    ∃ m, k ≤ m ∧ ∃ B : Mountain, ∃ f : build (front ++ [m]) = .ok B,
      (board (build_normal_of_success f)).Ordered := by
  let n := build_normal_of_success h
  have a : (F).width = front.length := build_size h
  let i : Fin (F).width := ⟨front.length-1,by omega⟩
  let m := (2 * (F).length i + 1) * (F).value (bottom n i) + k + 1
  have pos : 0 < m := Nat.zero_lt_succ _
  obtain ⟨C,f,_,_⟩ := build_total (legal_add (build_success_legal h) r pos)
  refine ⟨m,by unfold m; omega,C,f,?_⟩
  let H := Frame.ofMountain C
  let z := build_normal_of_success f
  have b : H.width = front.length + 1 := by
    change C.size = _
    simp [build_size f]
  let x : Fin H.width := ⟨front.length-1,by omega⟩
  let y : Fin H.width := ⟨front.length,by omega⟩
  have sh := initial_shared h f
  have c : i.val = x.val := rfl
  have d : i.val < front.length := Nat.sub_lt r Nat.zero_lt_one
  have ne : x.val + 1 = y.val := Nat.sub_add_cancel r
  have bound :
      (allowance (bottom z x) (bottom z y) + 1) * H.value (bottom z x) <
        H.value (bottom z y) := by
    have t : allowance (bottom z x) (bottom z y) ≤ 2 * (F).length i := by
      unfold allowance
      rw [length_eq sh c d]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [bottom_num f z (x:=y) rfl,← shared_num sh n z c d]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right t 1))
    unfold m
    omega
  obtain ⟨a',g,p⟩ := high_leg z (show Real (bottom z y) from Nat.zero_lt_one)
    (bottom_Q f z ne) bound
  have len : (board z).n = x.val + 1 + 1 := b.trans (congrArg Nat.succ ne.symm)
  apply Table.ordered_high len
  · apply o.part
    intro u v w j l
    rw [Table.take_n,len] at l
    have lj : j < x.val+1 := lt_of_lt_of_le l (min_le_left _ _)
    rw [Table.take_bit,and_iff_right lj]
    exact (shared_board n z sh
      (k:=u) (q:=v) (i:=w) (j:=j) (lj.trans_eq ne)).symm
  · rw [ne]
    exact high_match z p g

end OmegaY.Normalization.Low
