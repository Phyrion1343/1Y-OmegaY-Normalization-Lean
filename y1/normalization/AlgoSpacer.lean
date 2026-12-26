import AlgoSheet
import AlgoFlags
import Extended

/-! # Computing the one-column extension used by the protected rule -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}

def prefixCol (M : Mat) (n : Nat) (C : Col) : Sheet :=
  ⟨n+1,setAt M n C⟩

def Frame.block (f : Frame) (M : Mat) := prefixCol M f.s.x (f.front M)

def extraCol (M : Mat) (s : Site) := lead M s.a (prev M s.a s.h) (fun _ => ⊥)

def Frame.extraBlock (f : Frame) (M : Mat) :=
  prefixCol (f.block M).cols (f.s.x+1) (extraCol M f.s)

theorem projected_block (u : Shows A M A.n) (p : Plan w) :
    Records p.F ((view p).block M) := by
  refine ⟨p.slice.left.symm,?_⟩
  rw [p.slice.left]
  exact (shows_front u p).set (projected_col u p)

theorem prior_read (u : Shows A M A.n) (w : Gate A) :
    Reads w.X w.a w.anchor (prev M w.a (key w.H w.g)) := by
  have p := gate_rise w
  have v := u.change p.pre p.bound_col.le
  exact ((v.prev w.root.left w.H w.g).read w.root).shifted (w.clash.seam le_rfl).symm

theorem extra_last (u : Shows A M A.n) (w : Gate A) (b : i ≤ w.a) :
    Reads w.childTable i (w.a+1) (extraCol M (here w) i) := by
  have s : Same w.childTable w.X (w.a+1) := twig.same
  have y := shows_old u w
  have e := prior_read u w
  have l := Nat.lt_trans w.start_anchor w.axis
  change Reads w.childTable i (w.a+1)
    (lead M w.a (prev M w.a (key w.H w.g)) (fun _ => ⊥) i)
  rcases Nat.eq_or_lt_of_le b with rfl|b
  · rw [lead,if_neg (Nat.lt_irrefl _),if_pos rfl]
    exact e.shifted twig.link.symm
  rw [lead,if_pos b]
  have t := y.change s (Nat.succ_le_succ l.le)
  apply cap_read t (Nat.lt_succ_of_lt b) (t (Nat.lt_succ_self _) b)
  intro k q
  rw [s (Nat.lt_succ_self _),twig.last]
  constructor
  · exact fun g => ⟨(branch g.2.2 b).mp g.2.1,e.high g.2.2⟩
  rintro ⟨z,h⟩
  have a := e.bit.mpr ⟨.inr (Table.root z),h⟩
  exact ⟨b.le,Table.trans z a,a⟩

theorem extra_block (u : Shows A M A.n) (v : Extended w p.F T) :
    Records T ((view p).extraBlock M) := by
  have b := projected_block u p
  have z := p.slice.left
  have e : T.n = w.x+1+1 := by rw [v.len',z]
  refine ⟨e.symm,?_⟩
  change Shows T (setAt ((view p).block M).cols (w.x+1) (extraCol M (here w))) T.n
  rw [e,←z]
  apply (b.shows.change v.start le_rfl).set
  intro i l
  by_cases h : i ≤ w.a
  · exact (extra_last u w h).shifted v.last.symm
  change Reads T i p.F.n (lead M w.a (prev M w.a (key w.H w.g)) (fun _ => ⊥) i)
  rw [lead,if_neg (by omega : ¬i < w.a),if_neg (by omega : i ≠ w.a),reads_bot]
  rintro ⟨k,q,t⟩
  exact h (twig.last.mp (v.last.mp t)).1

end OneY.Normalization.Machine
