import AlgoGuard

/-! # Agreement of the computed split with its specified priority -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}

theorem no_urgent (u : Shows A M A.n) (g : p.Extra → ¬Risk A p.cutAt p.r p.K) :
    ¬(view p).urgent M A.n := fun t =>
  let h := (urgent_iff u p).mp t
  g h.1 h.2

theorem select_none (u : Shows A M A.n) (v : p.Plain p.cutAt) :
    (view p).select M A.n = none := by
  unfold Frame.select
  rw [if_neg (no_urgent u v.2.2),if_neg (mt (inherited_iff u p).mp v.2.1),
    if_neg (mt (direct_iff u p).mp v.1)]

theorem select_some (u : Shows A M A.n) (v : p.Pick c K r) :
    (view p).select M A.n = some (c,key K r) := by
  unfold Frame.select
  cases v with
  | low b y =>
    rw [if_pos ((urgent_iff u p).mpr ⟨b,y⟩)];rfl
  | inherited b y =>
    rw [if_neg (no_urgent u b),if_pos ((inherited_iff u p).mpr y)];rfl
  | direct b y t =>
    rw [if_neg (no_urgent u b),if_neg (mt (inherited_iff u p).mp y),
      if_pos ((direct_iff u p).mpr t)];rfl

end OneY.Normalization.Machine
