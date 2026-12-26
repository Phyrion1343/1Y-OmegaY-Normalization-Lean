import LowAllOrdered

/-!
# The value of an ordered table is forced by its first seam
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

open OneY.Normalization

theorem restore {T : Table} (o : T.Ordered) {s : ZeroY.Expr}
    (z : 0 < length s) (w : T.n = length s + 1)
    (p : T.Peak (length s) k q i) (u : p.down = code (snoc s z m)) :
    T = code (snoc s z (m+1)) := by
  obtain ⟨v,rfl⟩ := o.represent
  obtain ⟨b,r,e⟩ := snoc_split (t:=v) w z
  have pre : (code v).Same (code s) (length s) := by
    apply p.down_same.symm.trans
    rw [u]
    exact snoc_pre _ _
  have a : v.take (length s) = s := by
    apply code_injective
    rw [code_take]
    exact Table.take_eq pre (by omega) rfl
  have t : v = snoc s z b := e.trans (by simp only [a])
  clear e r a
  subst v
  cases b with
  | zero => exact False.elim (snoc_blank z p.bit)
  | succ b =>
    obtain ⟨l,r,t,f,j⟩ := snoc_down z b
    obtain ⟨rfl,rfl,rfl⟩ := p.unique f
    have same := congrArg ZeroY.Expr.values (code_injective (j.symm.trans u))
    simp [snoc] at same
    rw [same]

theorem thin_table {T U : Table} (e : T.n = U.n) (l : T.n ≤ 1) : T = U := by
  apply Table.ext e
  intro b r m t s
  constructor <;> intro a <;> have := Table.lt a <;> omega

theorem end_one {s : ZeroY.Expr} (z : 0 < length s)
    (g : build (s.values ++ [1]) = .ok A)
    (w : (board (build_normal_of_success g)).Same (code s) (length s)) :
    board (build_normal_of_success g) = code (snoc s z 0) := by
  let n := build_normal_of_success g
  refine Table.column_ext (w.trans (snoc_pre z 0).symm) ?_ (by simp) ?_
  · change A.size = _
    simp [build_size g,OneY.Normalization.length]
  intro k q i
  constructor
  · rintro ⟨x,y,u,a,_,_,cu,_,_,d⟩
    obtain ⟨v,c,real,hv⟩ := d.right.occurs n
    have high := d.port.above n
    rw [← hv] at high
    obtain ⟨p,r,t,b,_⟩ := real_lower_of_height_lt (u:=v) n.toOrdered
      (show Real (bottom n v.1) from Nat.zero_lt_one) (by rwa [bottom_height])
    have g' := (n.upper_nontrivial p v r t).trans_le (value_bottom_le n r)
    have row : p.1.val = s.values.length := (congrArg Fin.val (b.trans c)).trans cu
    rw [bottom_num g n row] at g'
    exact False.elim (lt_irrefl _ g')
  exact fun a => False.elim (snoc_blank z a)

end OmegaY.Normalization.Low
