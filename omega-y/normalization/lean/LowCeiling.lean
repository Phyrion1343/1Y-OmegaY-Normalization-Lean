import LowPeak

/-!
# An arbitrarily large last digit forces a high leg from its neighbour

While the search accepts the very first candidate, the earlier column
index moves upward. Each earlier node can pay for at most two short
edges. The quantitative bound suffices even if the prefix has tall rows.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row} {k : Nat}

variable {u v p r : F.Node}

def allowance (p u : F.Node) : Nat :=
  2 * (F.length p.1 - p.2.val) - Row.jump (F.height u) (F.height p)

theorem paid_less (n : F.Normal) (w : F.P u = some p) (t : F.upper u = some v)
    (e : (F.cell v).left = some (ref p)) (f : F.Q v = some r)
    (s : Short (F.height v)) :
    r.1 = p.1 ∧ allowance r v < allowance p u := by
  obtain ⟨z,a,_,_,g,i,_⟩ := Q_spec n.toOrdered f
  have eq : z = p := by
    have y := Option.some.inj (a.symm.trans e)
    apply Option.some.inj (show some z = some p by rw [← F.lookup_ref z,y,F.lookup_ref])
  subst z
  have upper : F.height v = Row.bump (F.height p) (Row.jump (F.height u) (F.height p)) := by
    rw [← aboveHeight_of_upper t,n.above_row w,Row.B,Row.bump_eq_of_jump_le
      (a:=F.height u) (b:=F.height p) le_rfl]
  have one : Row.jump (F.height u) (F.height p) ≤ 1 := by
    by_contra! k
    have b := s _ k
    rw [upper,Row.coeff_bump_at] at b
    omega
  refine ⟨g,?_⟩
  rcases lt_or_eq_of_le i with l|l
  · unfold allowance
    have len := congrArg F.length g
    have ip := p.2.isLt
    omega
  have same : r = p := by
    rcases r with ⟨x,k⟩
    dsimp only at g
    subst x
    exact congrArg (fun h => Sigma.mk p.1 h) (Fin.ext l.symm)
  subst r
  unfold allowance
  rw [upper,Row.jump_comm (Row.bump _ _),Row.jump_bump]
  have ip := p.2.isLt
  omega

theorem high_leg (n : F.Normal) {u p : F.Node} (r : Real u) (e : F.Q u = some p)
    (h : (allowance p u + 1) * F.value (bottom n p.1) < F.value u) :
    ∃ a, ¬ Short a ∧ Leg F a p.1 u.1 := by
  have rp := Q_real n.toOrdered r e
  have pos := n.real_positive p rp
  have le := value_bottom_le n rp
  rw [Nat.succ_mul] at h
  have w := (P_iff n.toOrdered).mpr ⟨p,e,Hit.here pos (by omega)⟩
  obtain ⟨v,t⟩ := n.upper_of_parent w
  obtain ⟨z,eq,_,g,d⟩ := n.upper_step u v r t
  have cz := Option.some.inj (eq.symm.trans w)
  subst z
  by_cases s : Short (F.height v)
  · obtain ⟨y,f⟩ := Q_exists_of_left n.toOrdered ⟨_,d⟩
    obtain ⟨c,b⟩ := paid_less n w t d f s
    have rv : Real v := by unfold Real; rw [(upper_spec t).2]; omega
    have q : (allowance y v + 1) * F.value (bottom n y.1) < F.value v := by
      rw [c]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (F.value (bottom n p.1)) b) (by omega)
    rw [← c,← (upper_spec t).1]
    exact high_leg n rv f q
  exact ⟨_,s,u,p,rfl,rfl,w,aboveHeight_of_upper t⟩
termination_by F.value u
decreasing_by omega

theorem high_match (n : F.Normal) (s : Leg F a i j) (g : ¬ Short a) :
    OneY.Normalization.Table.Match (board n) i.val (board n) j.val i.val := by
  intro k q r l
  change Bit F k q r _ ↔ Bit F k q r _
  rw [bit_named n,bit_named n]
  refine exists_congr fun b => and_congr_right fun t => ?_
  have z : b ≤ a := le_of_not_gt (fun u => g (t.mono u.le))
  rw [walk_inherit n (walk_iff.mpr (Path.one s)) l z]

end OmegaY.Normalization.Low
