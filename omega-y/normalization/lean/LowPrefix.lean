import LowEdges

/-!
# Transport across a common prefix, and stored left edges
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical
variable {A B : Mountain} {a b : Row} {k q i j t m : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B

theorem shared_symm (e : Shared A B m) : Shared B A m :=
  fun i h => (e i h).symm

theorem shared_move (n : (F).Normal) (l : (G).Normal) (s : Shared A B m)
    (h : j < m) (p : Walk F a i j) : Walk G a i j := by
  obtain ⟨x,y,rfl,rfl,h'⟩ := p
  exact s.path n l h' h

theorem shared_walk (n : (F).Normal) (l : (G).Normal) (s : Shared A B m)
    (h : j < m) : Walk F a i j ↔ Walk G a i j :=
  ⟨shared_move n l s h,shared_move l n (shared_symm s) h⟩

theorem move_bit (n : (F).Normal) (l : (G).Normal) (s : Shared A B m)
    (h : j ≤ m) (v : ∀ a, Short a → Walk F a i j → Walk G a i t)
    (e : Bit F k q i j) : Bit G k q i t := by
  obtain ⟨a,sh,rfl,d,p⟩ := (bit_named n).mp e
  refine (bit_named l).mpr ⟨a,sh,rfl,d.copy n ((p.lt n).trans_le h) ?_,v _ sh p⟩
  exact fun _ _ r => shared_walk n l s r

theorem shared_board (n : (F).Normal) (l : (G).Normal) (s : Shared A B m) :
    OneY.Normalization.Table.Same (board n) (board l) m := by
  intro k q i j h
  exact ⟨move_bit n l s h.le (fun _ _ => shared_move n l s h),
    move_bit l n (shared_symm s) h.le (fun _ _ => shared_move l n (shared_symm s) h)⟩

theorem build_board {w u v : List Nat} (f : build (w ++ u) = .ok A)
    (g : build (w ++ v) = .ok B) :
    OneY.Normalization.Table.Same (board (build_normal_of_success f))
      (board (build_normal_of_success g)) w.length :=
  shared_board _ _ fun _ h => build_common_prefix f g h

/-- A leg can be recognized by looking at the upper cell alone. -/
theorem edge_iff (n : (F).Normal) :
    Edge F a i j ↔ 1 < a ∧
      ∃ u : (F).Node, u.1.val = j ∧ (F).height u = a ∧
        ((F).cell u).left.map Ref.column = some i := by
  constructor
  · rintro ⟨x,y,rfl,rfl,u,p,rfl,rfl,h,rfl⟩
    obtain ⟨v,g⟩ := n.upper_of_parent h
    have d := (parent_below n h rfl).1
    obtain ⟨z,s,_,_,t⟩ := n.upper_step u v d.real g
    have e := Option.some.inj (s.symm.trans h)
    subst z
    refine ⟨(one_le_height n.toOrdered d.real).trans_lt d.lt,
      v,congrArg Fin.val (upper_spec g).1,(aboveHeight_of_upper g).symm,?_⟩
    rw [t]; rfl
  rintro ⟨b,u,rfl,rfl,e⟩
  obtain ⟨v,h,t,g,_⟩ := real_lower_of_height_lt (u := u) n.toOrdered
    (show Real (bottom n u.1) from Nat.zero_lt_one) (by rwa [bottom_height])
  obtain ⟨p,f,_,_,d⟩ := n.upper_step v u h t
  rw [d] at e
  exact ⟨p.1,u.1,Option.some.inj e,rfl,v,p,rfl,g,f,aboveHeight_of_upper t⟩

theorem lifted_edge (n : (F).Normal) (l : (G).Normal) (s : Shared A B m)
    (h : j < m) (e : Edge F a i j) : Edge G a i j := by
  obtain ⟨x,y,rfl,rfl,p⟩ := e
  exact s.leg n l p h

end OmegaY.Normalization.Low
