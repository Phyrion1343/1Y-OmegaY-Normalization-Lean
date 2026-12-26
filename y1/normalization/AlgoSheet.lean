import AlgoGate

/-! # Concrete width, free deletion and prefix replacement -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

structure Sheet where
  n : Nat
  cols : Mat

structure Records (A : Table) (W : Sheet) : Prop where
  len : W.n = A.n
  shows : Shows A W.cols A.n

namespace Sheet
variable (R : Sheet)

def cache : Sheet := ⟨R.n,(freeze R.cols R.n).get⟩

theorem cache_eq : R.cache = R := by simp only [cache,freeze_eq]

/-- Remove an independent interval and relabel the remaining links. -/
def remove (m d : Nat) : Sheet :=
  ⟨R.n-d,fun j i => back m d (R.cols (push m d j) (push m d i))⟩

/-- Prefix replacement with a free interval followed by a shifted
suffix. The first m columns are shared with the retained part. -/
def paste (m : Nat) (U : Sheet) : Sheet :=
  let d := U.n-m
  ⟨R.n+d,fun j =>
    if j < U.n then U.cols j else fun i =>
      if m ≤ i ∧ i < U.n then ⊥
      else move m d (R.cols (pull m d j) (pull m d i))⟩

end Sheet

variable {R U : Sheet}

theorem Records.unique (a : Records A R) (b : Records B R) : A = B := by
  have e := a.len.symm.trans b.len
  have t := b.shows
  rw [←e] at t
  exact (a.shows.same t).eq rfl e.symm

theorem Records.remove (u : Records B R) (h : Ins A B m d) :
    Records A (R.remove m d) := by
  constructor
  · change R.n-d = A.n
    rw [u.len,h.width,Nat.add_sub_cancel]
  intro j l i b
  have f : push m d j < B.n := by
    rw [h.width,←push_right d h.size]
    exact push_strict _ _ l
  have r := u.shows f (push_strict m d b)
  obtain ⟨C,s⟩ := exists_column A j
  have e := (s b).move_image h.slide l
  change Reads A i j (back m d (R.cols (push m d j) (push m d i)))
  rw [r.eq e,back_move];exact s b

theorem Records.paste (u : Records S R) (v : Records F U) (h : Paste S F B m) :
    Records B (R.paste m U) := by
  constructor
  · change R.n+(U.n-m) = B.n
    rw [u.len,v.len,h.ins.width]
  intro j l
  simp only [Sheet.paste,v.len]
  by_cases y : j < F.n
  · rw [if_pos y];exact (v.shows y).change h.start y
  rw [if_neg y]
  intro i b
  dsimp only
  by_cases t : m ≤ i ∧ i < F.n
  · rw [if_pos t,reads_bot]
    rintro ⟨k,q,p⟩
    exact h.ins.free t.1 (by rw [h.len];exact t.2) (by rw [h.len];exact Nat.le_of_not_lt y) p
  rw [if_neg t]
  let d := F.n-m
  have g : push m d (pull m d j) = j := push_pull (by
    change m+(F.n-m) ≤ j;rw [h.len];exact Nat.le_of_not_lt y)
  have f : push m d (pull m d i) = i := by
    rcases Nat.lt_or_ge i m with s|s
    · rw [pull_left _ s.le,push_left _ s]
    exact push_pull (by change m+(F.n-m) ≤ i;rw [h.len];omega)
  have a : pull m d j < S.n := by
    apply (push_less (m:=m) (n:=d)).mp
    rw [g,push_right d h.ins.size]
    exact l.trans_eq h.ins.width
  have c : pull m d i < pull m d j := (push_less (m:=m) (n:=d)).mp (by rw [f,g];exact b)
  have e := (u.shows a c).move_image h.ins.slide a
  change Reads B (push m d (pull m d i)) (push m d (pull m d j)) _ at e
  rwa [f,g] at e

end OneY.Normalization.Machine
