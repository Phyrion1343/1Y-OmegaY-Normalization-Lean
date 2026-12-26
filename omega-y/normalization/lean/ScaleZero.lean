import ScaleStrength

/-!
Old self roots and their images. Between the two zero degrees all addresses must pass through the original root.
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
end Table

namespace Addr
variable {K J P Q : Addr} {d i r b e j : ℕ}

theorem permits_down (v : P.permits e) (l : b ≤ e) : P.permits b := by
  cases P with
  | sky => trivial
  | tip P q k => exact Nat.lt_of_le_of_lt l v

theorem tip_mono (P : Addr) (d : ℕ) (l : b ≤ e) : P.tip d b ≤ P.tip d e := by
  rcases l.eq_or_lt with rfl|w
  · exact le_rfl
  exact (tip_right _ _ w).le

theorem peel_zero (v : (K.tip r b).Valid) (w : (P.tip i 0).Valid)
    (s : K.tip r b < P.tip i 0) (l : i ≤ r) : K < P.tip i 0 := by
  obtain ⟨g,y,z,e,t⟩ := before_zero v w s
  exact (le_of_not_gt (fun h => e.not_gt (lt_tip y (z.trans l) h _))).trans_lt (lt_tip y z t _)

theorem base_of_gap (v : (K.tip d b).Valid) (w : (P.tip d 0).Valid)
    (s : P.tip d 0 ≤ K.tip d b) (t : K.tip d b < P.tip i 0) : K = P := by
  have h := base_mono v.1 v.2.1 s
  exact le_antisymm (le_of_not_gt (fun e => t.not_ge
    ((tip_lt _ _ _).le.trans (lt_tip w.1 w.2.1 e _).le))) h

end Addr

variable {A : Table} {i d j g : Nat} {P J : Addr}
theorem Loc.raise_zero (h : Loc A d (P.tip d g)) (w : Table.Match A d A i d) :
    Loc A i (P.tip i 0) := by
  rcases h.prefix with rfl|s
  · exact Loc.head _ _ _
  exact Loc.after ((w (Table.lt s)).mp s) (Addr.permits_down h.valid.2.2 (Nat.zero_le _))

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)

theorem renew_self (P : Addr) (d i q : ℕ) :
    renew d i (P.tip d q) = P.tip i q := by simp [renew]

theorem renew_left (l : J.q < d) : renew d i J = J := by
  cases J with
  | sky => rfl
  | tip P q e => rw [renew,if_neg (show q ≠ d from l.ne)]

theorem Admissible.lip (p : Admissible d J) : J.lip d = J := by
  rcases Addr.lip_cases (h:=J) (a:=d) with s|⟨P,k,rfl,_⟩
  · exact s
  exact (Nat.succ_ne_zero k (p rfl)).elim

theorem renew_map (v : J.Valid) (l : J.q ≤ d) (e : d ≤ i) :
    renew d i J = J.map (push d (i-d)) := by
  cases J with
  | sky => rfl
  | tip P r k =>
    have r' : r ≤ d := l
    rw [Addr.map_tip,map_left v.1 (v.2.1.trans r')]
    rcases r'.eq_or_lt with rfl|s
    · rw [renew_self,push_at,Nat.add_sub_of_le e]
    rw [renew_left (show (P.tip r k).q < d from s),push_left s]

theorem Admissible.after_zero (u : Admissible d J) (v : J.Valid)
    (z : J ≠ .sky) (l : J.q ≤ d) (w : (P.tip d 0).Valid) (e : d ≤ i)
    (t : P.tip d 0 < J) : P.tip i 0 < J := by
  have h := Addr.old_below v w l z t (d:=i-d)
  rwa [Addr.map_tip,map_left w.1 w.2.1,push_at,Nat.add_sub_of_le e,u.lip] at h

theorem Admissible.no_gap (u : Admissible d J) (v : J.Valid)
    (z : J ≠ .sky) (l : J.q ≤ d) (w : (P.tip d 0).Valid) (e : d ≤ i)
    (t : P.tip d 0 ≤ J) (s : J < P.tip i 0) : J = P.tip d 0 :=
  t.eq_of_not_lt (fun b => s.asymm (u.after_zero v z l w e b)) |>.symm

end Table

end OmegaY.Normalization.Scale
