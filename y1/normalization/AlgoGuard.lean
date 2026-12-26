import AlgoFlags
import Space

/-! # Priority of row splits and the extra final child -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
variable {w : Gate A} {p : Plan w}

theorem risk_iff (u : Shows A M A.n) (o : Ordered A) :
    reaches M A.n t r (key K r) ↔ Risk A t r K := by
  rw [reaches_iff u o]
  exact ⟨by rintro ⟨i,b,z⟩;exact ⟨i,b,high_iff_tall.mpr z⟩,
    by rintro ⟨i,b,z⟩;exact ⟨i,b,high_iff_tall.mp z⟩⟩

def alert (M : Mat) (n t a : Nat) (h : Label) :=
  rootOf h < a ∧ reaches M n t (rootOf h) h ∧
    ∃ i < n, t ≤ i ∧ h ≤ M i a

instance (M : Mat) (n t a : Nat) (h : Label) : Decidable (alert M n t a h) := by
  unfold alert;infer_instance

theorem alert_ok (u : Shows A M A.n) (o : Ordered A) (l : a < t) (v : RowAt A a K r) :
    alert M A.n t a (key K r) ↔ RootAlert A t a K r := by
  unfold alert
  rw [root_key,risk_iff u o,alert_iff o l]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨i,b,e,h⟩
    exact ⟨i,e,(u b (Nat.lt_of_lt_of_le l e)).bit.mpr ⟨v,h⟩⟩
  rintro ⟨i,e,h⟩
  exact ⟨i,Table.bound h,e,(u (Table.bound h) (Table.lt h)).high h⟩

namespace Frame
variable (f : Frame) (M : Mat) (n : Nat)

abbrev keep := f.more M n ∨
  (f.retained M ∧ ¬(f.cap M ∧ reaches M n (f.s.tip+1) (rootOf f.k) f.k))

def start := if f.keep M n then f.b else f.s.tip+1

abbrev extra := f.cut M ∨
  (f.cap M ∧ f.keep M n ∧ ¬f.more M n ∧ ¬reaches M n (f.s.tip+1) f.s.a f.s.h)

abbrev urgent := f.extra M n ∧ reaches M n (f.start M n) (rootOf f.k) f.k
abbrev inherited := alert M n (f.start M n) f.s.a f.s.h
abbrev direct := reaches M n (f.start M n) f.s.a f.s.h

abbrev spacer (c : Nat) := c < rootOf f.k ∧ rootOf f.k ≤ f.s.a ∧
  reaches M n f.s.tip (rootOf f.k) f.k

def select : Option (Nat × Label) :=
  if f.urgent M n then some (rootOf f.k,f.k)
  else if f.inherited M n then some (rootOf f.s.h,f.s.h)
  else if f.direct M n then some (f.s.a,f.s.h)
  else none

end Frame

theorem keep_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).keep M A.n ↔ p.Keep :=
  or_congr (more_iff u p) (and_congr (projected_seam u p)
    (not_congr (and_congr (cap_iff u p)
      (risk_iff (t:=w.last+1) (r:=p.r) (K:=p.K) u w.valid))))

theorem start_eq (u : Shows A M A.n) (p : Plan w) :
    (view p).start M A.n = p.cutAt := by
  unfold Frame.start
  rcases p.cutting with ⟨b,e⟩|⟨b,e⟩
  · rw [if_pos ((keep_iff u p).mpr b),e];rfl
  · rw [if_neg (mt (keep_iff u p).mp b),e];rfl

theorem extra_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).extra M A.n ↔ p.Extra :=
  or_congr (cut_iff u p) (and_congr (cap_iff u p) (and_congr (keep_iff u p)
    (and_congr (not_congr (more_iff u p)) (not_congr
      (reaches_iff (t:=w.last+1) (a:=w.a) (K:=w.H) (r:=w.g) u w.valid)))))

theorem urgent_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).urgent M A.n ↔ p.Extra ∧ Risk A p.cutAt p.r p.K := by
  unfold Frame.urgent
  rw [start_eq u p]
  exact and_congr (extra_iff u p) (risk_iff u w.valid)

theorem inherited_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).inherited M A.n ↔ RootAlert A p.cutAt w.a w.H w.g := by
  unfold Frame.inherited
  rw [start_eq u p]
  exact alert_ok u w.valid p.first w.row

theorem direct_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).direct M A.n ↔ Tall A p.cutAt w.a w.H w.g := by
  unfold Frame.direct
  rw [start_eq u p]
  exact reaches_iff u w.valid

theorem spacer_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).spacer M A.n c ↔ p.Space c :=
  and_congr Iff.rfl (and_congr Iff.rfl (risk_iff (r:=p.r) (K:=p.K) (t:=w.last) u w.valid))

end OneY.Normalization.Machine
