import Frame
import LiftEmbedding

/-! # Carrying an entire one-sided embedding across a changed anchor -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {a d k q i : Nat} {f : Stretch}

local notation "H" => Stretch.shift a d
local notation "J" => Stretch.shift (f a) d

/-- Only the anchor needs exactness. All subsequent columns, including
a possible extra child, need just their positive images. -/
structure ShiftCover (A X : Table) (a d : Nat) : Prop where
  first : Slide A X a d (a+1)
  inc : Injects A X (Stretch.shift a d).up

theorem ShiftCover.stop (h : Slide B Y (f a) d (f (a+1))) (lin : f.Linear a)
    (t : Stop B f k q i) :
    (J).up i = (J).up (f (f.dn i)) ∨
    Y k ((J).up q) ((J).up i) ((J).up (f (f.dn i))) := by
  rcases Nat.lt_or_ge i (f a) with r|r
  · have e := f.adj.mpr (Nat.le_of_lt r)
    exact t.imp (congrArg (J).up) (h.image (f.strict (Nat.lt_succ_of_le e))).mpr
  · exact .inl (congrArg (J).up (lin.back r).1.symm)

theorem ShiftCover.after (t : ShiftCover A X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1))
    (lin : f.Linear a) (pre : Same Y B (f a+1))
    (old : Same X A (a+1)) (gap : Within X B f a d) (pos : 0 < d) :
    Injects B Y (J).up := by
  have e : ∀ i, f ((H).up i) = (J).up (f i) := commute_up lin d
  have w : a+1+d ≤ X.n := by
    have u := t.inc.bound (show a < A.n from b.size)
    change push a d a < X.n at u
    rw [push_base] at u
    omega
  have h := Rebase.transport_slide t.first b c lin pre gap pos (Nat.lt_succ_self _) b.size w old
  have u : ∀ {i}, i < B.n → (J).up i < Y.n := by
    intro i l
    rcases Nat.lt_or_ge i (f a) with r|r
    · have z : (J).up i = i := push_left d r
      rw [z]
      exact Nat.lt_trans r (c.inside c.size)
    have r' := (lin.back r).1
    have im := c.inside (t.inc.bound (b.below (by rwa [r'] : f (f.dn i) < B.n)))
    rwa [e,r'] at im
  refine ⟨u,fun l _ => (J).strict l,?_⟩
  intro k q i j l z
  rcases Nat.lt_or_ge j (f (a+1)) with v|v
  · exact (h.image v).mpr z
  obtain ⟨lo,_⟩ := b.project_ok v l
  have r := (b.linear.back v).1
  have v' : B k q i (f (f.dn j)) := by rwa [r]
  obtain ⟨⟨g,w'⟩,a'⟩ := (b.rel lo).mp v'
  have im := c.injects.apply (t.inc.apply a')
  rw [e,e,e,r] at im
  have z' : Y k ((J).up q) ((J).up (f (f.dn i))) ((J).up j) := by
    rcases ShiftCover.stop h lin g with r'|r'
    · rw [r']; exact im
    · exact refine im r'
  rcases ShiftCover.stop h lin w' with r'|r'
  · rw [r']; exact z'
  · exact trans r' z'

end OneY.Normalization.Table
