import cli.CheckPath

/-! # Reach a given column with the least possible number of copies -/
namespace OneY.Normalization.Route
open Numeric RootIndexed Machine Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {s t u v : Expr} {i j a b c d L K n : Nat} {z : RootAddress}

/-- The pivot and root are zero-based. Column j must be present. -/
def copiesFor (i a j : Nat) := (j-i)/(i-a)+1

theorem copiesFor_spec (p : a < i) (w : i ≤ j) (m : Nat) :
    copiesFor i a j ≤ m ↔ j < border i a m := by
  rw [copiesFor,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by omega)]
  unfold border
  omega

def frame (u : Expr) (a j b c : Nat) : Round :=
  let i := length u - 1
  let k := copiesFor i a j
  ⟨length u,a+1,k,j+1,border i a k - (j+1),b,c,b-c⟩

theorem cut_stable (g : Bad u z) (e : v = (expand u K).take L)
    (p : length u-1 ≤ j) (w : j < v.values.length) :
    j < L ∧ j < border (length u-1) z.column K ∧
    (expand u (copiesFor (length u-1) z.column j)).take (j+1) = v.take (j+1) := by
  have a : v.values.length = min L (length (expand u K)) := by rw [e]; exact List.length_take
  rw [a,g.size] at w
  obtain ⟨h,b⟩ := Nat.lt_min.mp w
  have k := (copiesFor_spec g.left p K).mpr b
  have y := expandValues_nested_take u.values u.legal k
  let n := copiesFor (length u-1) z.column j
  have x := (copiesFor_spec g.left p n).mp (Nat.le_refl _)
  rw [← g.size] at x
  change (expand u K).values.take (length (expand u n)) = (expand u n).values at y
  refine ⟨h,b,Expr.ext ?_⟩
  rw [e]
  change (expand u n).values.take (j+1) = ((expand u K).values.take L).take (j+1)
  rw [← y,List.take_take,List.take_take,min_eq_left x,min_eq_left h]

theorem cut_form (w : j < v.values.length) :
    (v.take (j+1)).values = v.values.take j ++ [digit v j] := by
  change v.values.take (j+1) = _
  rw [List.take_succ_eq_append_getElem w,digit,List.getElem?_eq_getElem w,Option.getD_some]

theorem drop_cut (w : j < v.values.length) (p : 0 < j) (h : 0 < c) (l : c ≤ digit v j)
    (e : t.values = v.values.take j ++ [c]) :
    dropTo (v.take (j+1)) c = some t := by
  have a : length (v.take (j+1)) = j+1 := by
    change (v.values.take (j+1)).length = _
    rw [List.length_take,min_eq_left w]
  have x : digit (v.take (j+1)) j = digit v j := by
    change ((v.values.take (j+1))[j]?).getD 1 = _
    rw [List.getElem?_take_of_lt (by omega)]
    rfl
  unfold dropTo
  split
  · congr 1
    apply Expr.ext
    change (v.values.take (j+1)).take (length (v.take (j+1))-1) ++ [c] = _
    rw [a,Nat.add_sub_cancel,List.take_take,min_eq_left (Nat.le_succ j),e]
  · rename_i no
    rw [a,Nat.add_sub_cancel,x] at no
    exact (no ⟨p,h,l⟩).elim

theorem frame_ok (g : Bad u z) (e : v = (expand u K).take L)
    (p : length u-1 ≤ j) (w : j < v.values.length) (h : 0 < c) (l : c ≤ digit v j)
    (f : t.values = v.values.take j ++ [c]) :
    step L u (frame u z.column j (digit v j) c) = some t := by
  let n := copiesFor (length u-1) z.column j
  obtain ⟨jL,_,eq⟩ := cut_stable g e p w
  have b := (copiesFor_spec g.left p n).mp (Nat.le_refl _)
  have act : findBadRoot u.values u.legal (length u-1) = some z := g
  have jpos := g.left
  unfold frame
  dsimp only
  unfold step
  dsimp only
  rw [if_pos (show j+1 ≤ L ∧ length u = length u from ⟨jL,rfl⟩)]
  split
  · rename_i miss
    rw [snapshot_eq,act] at miss
    contradiction
  rename_i q get
  have val := get
  rw [snapshot_eq,act,Option.map_some] at val
  obtain rfl := Option.some.inj val
  rw [word_eq,eq]
  have last : ((expand u n).values.take (j+1)).getLast? = some (digit v j) := by
    change ((expand u n).take (j+1)).values.getLast? = _
    rw [eq,cut_form w]
    simp
  have tot : length (expand u n) = j+1 + (border (length u-1) z.column n - (j+1)) :=
    by rw [g.size];omega
  split
  · exact drop_cut w (by omega) h l f
  · rename_i no
    exact (no ⟨rfl,tot,last,by omega⟩).elim

end OneY.Normalization.Route
