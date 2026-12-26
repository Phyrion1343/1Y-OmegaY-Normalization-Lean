import AlgoRaise
import AlgoCopy

/-! # Single-column evaluation of an arbitrarily long periodic extension -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

/-- For the controller ending at m we only need its raised last
column and the bad root a. -/
def raisedCol (M : Mat) (m : Nat) := up M m (M m)
def anchor (M : Mat) (m : Nat) := upIndex M m (M m)

theorem controller (u : Shows A M n) (l : m < n) (p : Rise A G m K r a) :
    Column G m (raisedCol M m) ∧ anchor M m = a := by
  have t := u.change p.pre l.le
  have v := (u l).change p.same (Nat.lt_succ_self m)
  exact ⟨up_column p.peak p.ordered t v,up_index p.peak p.ordered t v⟩

def offset (a m t : Nat) := (t-(a+1))/(m-a)*(m-a)

def predict (M : Mat) (a m t : Nat) :=
  let d := offset a m t
  copy M a d (M (t-d))

theorem offset_eq (l : a < x) (w : x ≤ m) (n : Nat) :
    offset a m (x+n*(m-a)) = n*(m-a) := by
  have b : 0 < m-a := by omega
  have c : x+n*(m-a)-(a+1) = x-(a+1)+n*(m-a) := by omega
  rw [offset,c,Nat.add_mul_div_right _ _ b,Nat.div_eq_of_lt (by omega : x-(a+1) < m-a),
    Nat.zero_add]

/-- Any prefix that already agrees with a tiled extension provides
all the reference entries for its next column. -/
theorem predict_column (u : Shows Z M t) (s : Tiles A Z a m n)
    (l : a < m) (w : m < t) (e : t ≤ border m a n) :
    Column Z t (predict M a m t) := by
  obtain ⟨x,b,g,f,rfl⟩ := offset_exists l w
  have y : b+1 ≤ n := by
    by_contra! c
    have q := border_mono m a (Nat.le_of_lt_succ c)
    rw [border_succ l b] at q
    omega
  let d := (b+1)*(m-a)
  have p := u.change s.start.symm (show m+1 ≤ x+d from w)
  have v := copy_column (p (Nat.lt_succ_of_le f)) (s.block _ y) (Nat.lt_succ_of_le f)
    g (u.trim (by change a+d+1 ≤ x+d;omega))
  rw [push_right _ g.le] at v
  unfold predict
  simp only [offset_eq g f,Nat.add_sub_cancel]
  exact v

structure Periodic {A G : Table} {m K r a : Nat} (p : Rise A G m K r a) (Z : Table) :
    Prop where
  ord : Ordered Z
  width : A.n ≤ Z.n
  tiles : Tiles p.peak.down Z a m (A.n+1)
  stride : Slide Z Z a (m-a) (A.n+1)
  desc : Desc Z G

theorem periodic (p : Rise A G m K r a) : ∃ Z, Periodic p Z := by
  obtain ⟨Z,w,b,Y,t,s⟩ := p.peak.move p.width (A.n+2)
  have l := p.peak.left
  have u := Nat.le_mul_of_pos_right (A.n+1) (Nat.sub_pos_of_lt l)
  have len : A.n+(m-a)+1 ≤ border m a (A.n+2) := by
    unfold border;rw [Nat.succ_mul];omega
  have v : A.n+1 ≤ border m a (A.n+1)+1 := by unfold border;omega
  have z := t.period l (Nat.succ_pos 0) (Nat.le_refl (A.n+2))
  rw [Nat.one_mul] at z
  have e : A.n ≤ Z.n := by omega
  have z' : Slide Z Z a (m-a) (A.n+1) := by
    apply ((z.restrict v).congr (s.symm.restrict (by omega))).same s.symm
    intro i hi
    change push _ _ _ < _
    unfold push;split <;> omega
  exact ⟨Z,p.ordered.step w,e,(t.restrict (Nat.le_succ _)).earlier
    (s.restrict (border_strict l (Nat.lt_succ_self _))),z',.single w⟩

end OneY.Normalization.Machine
