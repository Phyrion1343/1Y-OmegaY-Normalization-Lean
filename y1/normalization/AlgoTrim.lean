import AlgoGuard
import Ending

/-! # The terminal correction after splitting a row -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}

/-- Read a column after retaining exactly the bits at or below
the terminal peak. On its right the cutoff is strict. -/
def trim (M : Mat) (C : Col) (h : Label) (z : Nat) : Col :=
  fun i => min (C i) (if i ≤ z then floor M i h else prev M i h)

theorem before_iff (u : Shows A M n) (l : i < n) (v : RowAt A i k q) :
    key k q ≤ prev M i (key K r) ↔ key k q < key K r :=
  ⟨fun b => lt_of_le_of_lt b (u.prev l _ _).lt,(u.prev l K r).greatest v⟩

theorem cutoff_iff (u : Shows A M n) (l : i < n) (v : RowAt A i k q) :
    key k q ≤ (if i ≤ z then floor M i (key K r) else prev M i (key K r)) ↔
      Under k q i K r z := by
  by_cases e : i ≤ z
  · rw [if_pos e,u.floor_iff l v,key_le,Under];omega
  rw [if_neg e,before_iff u l v,key_lt,Under];omega

theorem trim_column (u : Shows A M t) (g : Trimmed A Y t K s z)
    (v : Column Y t C) : Column A t (trim M C (key K s) z) := by
  intro i l
  let b := if i ≤ z then floor M i (key K s) else prev M i (key K s)
  have y : Valid A i b := by
    unfold b
    split
    · exact u.floor_valid l _
    exact (u.prev l _ _).valid
  apply (((v l).valid.change g.pre l).min y).read
  intro k q
  rw [g.iff,(v l).bit,le_min_iff]
  constructor
  · rintro ⟨⟨p,e⟩,a⟩
    have p' := p.change g.pre l
    exact ⟨p',e,(cutoff_iff u l p').mpr a⟩
  rintro ⟨p,c,d⟩
  exact ⟨⟨p.change g.pre.symm l,c⟩,(cutoff_iff u l p).mp d⟩

def finalRow (a : Nat) (h m : Label) :=
  if rootOf m = a ∧ m ≤ h then m else move a 1 m

def finalParent (M : Mat) (n a x : Nat) (h m : Label) (y : Nat) :=
  if y = a ∧ m ≤ h ∧ ¬reaches M n (x+1) (rootOf m) m then a else push a 1 y

theorem division_edge (t : Division A B a H g x) :
    Edge B a (a+1) H g := ⟨t.link,fun ⦃_ _⦄ e => t.cap e⟩

theorem division_iff (t : Division A B a H g x) (e : RowAt A a K r) :
    B K r a (a+1) ↔ key K r ≤ key H g := by
  rw [(reads_key.mpr (division_edge t)).bit]
  exact and_iff_right (e.change t.same (Nat.lt_succ_self _))

theorem final_row (t : Division A B a H g x) (v : Ending A B a x K r y s z) :
    finalRow a (key H g) (key K r) = key K s := by
  rw [finalRow,root_key]
  split
  · rename_i e
    have c : RowAt A a K r := .inl e.1
    have h := (division_iff t c).mpr e.2
    rw [e.1] at h
    rw [v.lower e.1 h,e.1]
  rename_i b
  rw [move_key]
  rcases v.row with e|⟨e,_,l⟩
  · rw [e]
  subst r
  exact False.elim (b ⟨rfl,(division_iff t (.inl rfl)).mp l⟩)

theorem final_parent (u : Shows A M A.n) (o : Ordered A) (t : Division A B a H g x)
    (v : Ending A B a x K r y s z) :
    finalParent M A.n a x (key H g) (key K r) y = z := by
  rw [finalParent,root_key]
  split
  · rename_i e
    have c : RowAt A a K r := by rw [←e.1];exact at_row v.old.bit
    have f := (v.special e.1 ((division_iff t c).mpr e.2.1)).2
    exact (f.resolve_right (mt (risk_iff u o).mpr e.2.2)).symm
  rename_i b
  rcases v.place with e|⟨e,_,_,l,h⟩
  · exact e.symm
  have c : RowAt A a K r := by rw [←e];exact at_row v.old.bit
  exact False.elim (b ⟨e,(division_iff t c).mp l,mt (risk_iff u o).mp h⟩)

end OneY.Normalization.Machine
