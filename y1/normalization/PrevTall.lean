import PrevTree

/-! # High branches and their ends under a split -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace Division
variable (v' : Division A B a H g x)
include v'
local notation "μ" => push a 1

theorem sends_tall (o : Ordered A) (l : a < i) (u : t ≤ x) (h : TallAt A i K r t) :
    TallAt B (i+1) K (μ r) (t+1) := by
  obtain ⟨b,k,q,v,z,g',f⟩ := h.direct o
  have t' := (v'.route' o (Nat.le_of_lt (Nat.lt_trans l v.path.lt)) u).mpr z
  rcases v'.preserve_bit l (Nat.le_trans z.le u) g' with e|⟨e,w⟩
  · exact ⟨_,_,_,e,f.imp_right (fun g => ⟨g.1,push_strict _ _ g.2⟩),t'⟩
  exact ⟨_,_,_,w,f.imp_right (fun g => ⟨g.1,by rw [push_left _ (by omega : r < a)];omega⟩),t'⟩

theorem sees_tall (o : Ordered A) (l : a ≤ i) (u : t ≤ x) (h : TallAt B (i+1) K (μ r) (t+1)) :
    TallAt A i K r t := by
  obtain ⟨b,k,q,c,z,b',f⟩ := h.direct v'.valid
  have v := c.path.lt
  have w := z.le
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have b'' := v'.old_image (by omega : a < b) (by omega) b'
  rw [← push_right 1 l,pull_push] at b''
  exact ⟨_,_,_,b'',f.imp_right (fun g => ⟨g.1,(Stretch.shift a 1).follows g.2⟩),
    (v'.route' o (by omega) u).mp z⟩

theorem prev_end (o : Ordered A) (l : a < i) (u : i ≤ x) (e : EndAt B (i+1) k (μ r) (t+1)) :
    EndAt A i k r t := by
  have w := v'.closed (Nat.lt_succ_of_lt l) (Nat.succ_le_succ u) e.1.path
  have m := e.1.path.lt
  refine ⟨v'.sees_tall o (Nat.le_of_lt l) (by omega) e.1,?_⟩
  rintro ⟨j,v,t'⟩
  have x' : j ≤ x := by
    by_contra g'
    exact v'.high.skip o l u (o.interval t'.path (by omega) (by omega))
  exact e.2 ⟨_,Nat.succ_le_succ v,v'.sends_tall o l x' t'⟩

theorem old_top (l : a < t) (u : t ≤ x) (w : a ≤ i)
    (b : Top B (t+1) K (i+1)) : Top A t K i := by
  obtain ⟨j,f⟩ := b
  have v := v'.old_image l u f.bit
  obtain ⟨K',r,y,p⟩ := (touch v).peak
  obtain ⟨q,b,h,e,_⟩ := v'.give_top l u p
  obtain ⟨g',j',_⟩ := h.unique f
  subst q;subst K'
  have z : r = i := by
    rcases e with k|⟨_,_⟩
    · rw [← push_right 1 w] at k;exact ((push_inj a 1).mp k).symm
    omega
  subst r
  exact ⟨_,p⟩
end Division

end OneY.Normalization.Table
