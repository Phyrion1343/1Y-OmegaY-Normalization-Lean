import AlgoProject
import Pay

/-! # The two possible non-image cases of a projected peak -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {p : Peak F x K r y}

/-- To the right of the projected peak the entries are exact images. -/
theorem right_sample (u : Shows X M (x+d+1)) (t : Slice p X B Y a d)
    (l : y < j) (b : j < x) (g : Reads F j x h) :
    sample M a d x j = move a d h := by
  have z := (g.shifted (down_right p l).symm).move_image t.floor (Nat.lt_succ_self x)
  rw [push_right _ t.cut.le] at z
  exact (sample_read u t.cut b).eq (z.shifted (t.right (push_strict _ _ l)))

theorem strip_floor (v : Shows F M x) (t : Slice p X B Y a d) :
    Reads B (push a d y) (x+d) (move a d (prev M y (key K r))) := by
  have z := ((v.prev p.left K r).read p).move_image t.floor (Nat.lt_succ_self x)
  rwa [push_right _ t.cut.le] at z

theorem sample_lower (u : Shows X M (x+d+1)) (v : Shows F M x) (t : Slice p X B Y a d) :
    move a d (prev M y (key K r)) ≤ sample M a d x y := by
  apply (strip_floor v t).le.mpr
  intro k q b
  exact (sample_read u t.cut p.left).high (t.lower le_rfl b)

def Miss (X : Table) (a d x K r y : Nat) :=
  ¬ X K (push a d r) (push a d y) (x+d)

/-- A nontrivial root label inside the strip must project to (K,a).
No choice of a new row in the gap is needed. -/
theorem strip_sample (u : Shows X M (x+d+1)) (v : Shows F M x) (t : Slice p X B Y a d)
    (f : Miss X a d x K r y) (l : move a d (prev M y (key K r)) < sample M a d x y) :
    a ≤ y ∧ inGap a d (sample M a d x y) ∧ restore M a d x y = key K r := by
  rcases label_cases (sample M a d x y) with e|⟨k,q,e⟩
  · exact False.elim (not_lt_of_ge (e.trans_le bot_le) l)
  have b := (sample_read u t.cut p.left).get e
  obtain ⟨rfl,g,_⟩ := t.at_root b (fun z => not_lt_of_ge
    (e.trans_le ((strip_floor v t).high z)) l)
  change pull a d q = r at g
  have w : q ≠ push a d r := fun y => f (y ▸ b)
  have s : a ≤ q := by
    by_contra! m
    rw [pull_left d m.le] at g
    exact w (by rw [←g,push_left d m])
  have z : q < a+d := by
    by_contra! m
    exact w (by rw [←g,push_pull m])
  have h : r = a := g.symm.trans (pull_gap s z.le)
  refine ⟨h ▸ p.root_le,?_,?_⟩
  · rw [e]
    exact ⟨key_bot,s,z⟩
  rw [restore,e,back_key,g]

theorem strip_limit (u : Shows X M (x+d+1)) (v : Shows F M x) (t : Slice p X B Y a d)
    (f : Miss X a d x K r y) (e : sample M a d x y = move a d (prev M y (key K r))) :
    y = a ∧ X K r a (a+d) := by
  by_contra h
  rcases t.hit (fun g z => h ⟨g,z⟩) with b|⟨rfl,_,b⟩
  · exact f b
  have l := (sample_read u t.cut p.left).high b
  rw [e,le_move,pull_gap (Nat.le_refl _) (Nat.le_add_right _ _)] at l
  exact not_lt_of_ge l (v.prev p.left K r).lt

end OneY.Normalization.Machine
