import DiffOrder

/-! # The interval between the images of two consecutive columns -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A D X Y : Table} {x K r y a d k q i j : Nat}

/-- Every demand in the gap of the last anchor, moved back to a,
is provided by the connection from a. This is the exact bit bound
needed from the copied control blocks. -/
def Filled (X : Table) (a d : Nat) :=
  ∀ ⦃k q i⦄, a ≤ i → X k q i (a+d) → X k (pull a d q) a (a+d)

/-- D is the image of the lowered projection. Y is the image of the
projection itself. The requested column lies in the half-open interval
(D,Y]. The actual table X determines both images up to the last column. -/
structure Slice (p : Peak A x K r y) (X D Y : Table) (a d : Nat) : Prop where
  left : A.n = x+1
  width : X.n = x+d+1
  cut : a < x
  pos : 0 < d
  pre : Same X A (a+1)
  floor : Slide p.down D a d (x+1)
  ceil : Slide A Y a d (x+1)
  start : Same D X (x+d)
  end' : Same X Y (x+d)
  above : Short D (x+d) X (x+d) (x+d)
  below : AtMost X Y (x+d)
  ordered : Ordered X
  filled : Filled X a d

namespace Slice
variable {p : Peak A x K r y}
local notation "H" => Stretch.shift a d

theorem slide (t : Slice p X D Y a d) : Slide A X a d x :=
  (t.ceil.restrict (Nat.le_succ _)).same t.end'.symm (by
    intro j u
    have v := (H).strict u
    rwa [show (H).up x = x+d from push_right _ (Nat.le_of_lt t.cut)] at v)

theorem anchor (t : Slice p X D Y a d) : a+d < x+d := Nat.add_lt_add_right t.cut d

theorem fx (t : Slice p X D Y a d) : (H).up x = x+d := push_right _ (Nat.le_of_lt t.cut)

theorem interval (t : Slice p X D Y a d) : Diff D Y (x+d) ((H).up y) := by
  have u := t.start.trans t.end'
  have e : Same D Y ((H).up x) := by rw [t.fx];exact u
  have v := p.diff.map t.floor t.ceil e (Stretch.shift_thin t.cut d)
  rwa [t.fx] at v

theorem changed (t : Slice p X D Y a d) (h : Diff D X (x+d) i) : i ≤ (H).up y :=
  t.interval.between h t.below t.end'

theorem right (t : Slice p X D Y a d) (l : (H).up y < i) :
    D k q i (x+d) ↔ X k q i (x+d) := by
  obtain ⟨_,g⟩ := t.above.diff
  exact g.right (Nat.lt_of_le_of_lt (t.changed g) l)

theorem lower (t : Slice p X D Y a d) (l : (H).up y ≤ i)
    (b : D k q i (x+d)) : X k q i (x+d) := by
  obtain ⟨_,g⟩ := t.above.diff
  rcases Nat.eq_or_lt_of_le (Nat.le_trans (t.changed g) l) with e|e
  · subst i; exact g.mono t.start b
  · exact (g.right e).mp b

theorem upper (t : Slice p X D Y a d) (l : (H).up y ≤ i)
    (b : X k q i (x+d)) : Y k q i (x+d) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨m,_,_,z,c,e⟩ := t.below.more t.end' b h
  have v := Nat.lt_of_le_of_lt l z
  exact e ((t.right v).mp ((t.interval.right v).mpr c))

theorem image (t : Slice p X D Y a d) (l : y ≤ i) (b : p.down k q i x) :
    X k ((H).up q) ((H).up i) (x+d) := by
  apply t.lower ((H).mono l)
  rw [← t.fx]
  exact (t.floor.image (Nat.lt_succ_self _)).mpr b

theorem at_root (t : Slice p X D Y a d) (v : X k q ((H).up y) (x+d))
    (b : ¬ D k q ((H).up y) (x+d)) :
    k = K ∧ (H).dn q = r ∧ Stop X (H) k q q := by
  have u := t.upper (Nat.le_refl _) v
  have hy := (H).strict p.left
  have z := (H).dn_mono (le u)
  rw [(H).project] at z
  rw [← t.fx] at u b
  have ax : (H).dn ((H).up y) < x := by rw [(H).project];exact p.left
  obtain ⟨ad,g⟩ := (t.ceil (Nat.lt_succ_self _) ax).mp u
  have e : Same D Y ((H).up x) := by rw [t.fx];exact t.start.trans t.end'
  have z' := (H).strict (Nat.lt_of_le_of_lt z p.left)
  have a' := (admit_same e (by rw [(H).project];exact hy) z').mpr ad
  have w : ¬ p.down k ((H).dn q) ((H).dn ((H).up y)) x :=
    fun j' => b ((t.floor (Nat.lt_succ_self _) ax).mpr ⟨a',j'⟩)
  rw [(H).project] at w g
  obtain ⟨_,rfl,m⟩ : y = y ∧ k = K ∧ (H).dn q = r :=
    Classical.byContradiction fun ne => w ((p.right_iff (Nat.le_refl _)).mpr ⟨g,ne⟩)
  have u' : Same X Y ((H).up x) := by rw [t.fx];exact t.end'
  exact ⟨rfl,m,((admit_same u' (by rw [(H).project];exact hy) z').mpr ad).1⟩

end Slice

end OneY.Normalization.Table
