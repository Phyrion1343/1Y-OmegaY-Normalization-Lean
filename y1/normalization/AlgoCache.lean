import AlgoMass

/-! # Tabulating the finite part of a profile, with an exact linear tail -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

/-- Box functions after tabulation so the generated code builds
the lookup array once, before its first use. -/
structure Stored (α : Type) where
  get : α

/-- Tabulate a finite part of a function. The fallback preserves
extensional equality even for accesses beyond the stored prefix. -/
def memo {α : Type} (n : Nat) (f : Nat → α) : Stored (Nat → α) :=
  let a := Array.ofFn (n:=n) fun i => f i.val
  ⟨fun i => if h : i < a.size then a[i] else f i⟩

theorem memo_eq {α : Type} (n : Nat) (f : Nat → α) : (memo n f).get = f := by
  funext i
  dsimp only [memo]
  split
  · rw [Array.getElem_ofFn]
  rfl

/-- Keep both dimensions in actual arrays. In particular, row lookup
must not construct a new inner array for each column access. -/
@[noinline] def tabulate {α : Type} (n : Nat) (w : Nat → Nat)
    (f : Nat → Nat → α) : Stored (Nat → Nat → α) :=
  let a := Array.ofFn (n:=n) fun i => Array.ofFn (n:=w i.val) fun j => f i.val j.val
  ⟨fun i j => if l : i < a.size then
    let row := a[i]
    if b : j < row.size then row[j] else f i j
    else f i j⟩

theorem tabulate_eq {α : Type} (n : Nat) (w : Nat → Nat)
    (f : Nat → Nat → α) : (tabulate n w f).get = f := by
  funext i j
  dsimp only [tabulate]
  split
  · simp only [Array.getElem_ofFn]
    split <;> rfl
  rfl

def freeze (M : Mat) (n : Nat) : Stored Mat := tabulate n id M

theorem freeze_eq (M : Mat) (n : Nat) : (freeze M n).get = M := by
  exact tabulate_eq _ _ _

def tailLayer (M : Mat) (i : Nat) := tier (top (M i) i) + 1

theorem high_top (z : tailLayer M i ≤ k) : top (M i) i < key k q := by
  unfold tailLayer at z
  rcases label_cases (top (M i) i) with e|⟨J,r,e⟩
  · rw [e];exact bot_key
  rw [e,tier_key] at z
  rw [e,key_lt];exact .inl z

theorem high_term (z : tailLayer M i ≤ k) :
    term M P i k q = if q = i then 1 else 0 := by
  by_cases b : q = i
  · subst q
    have t : value P i (clip (M i) (key k i)) = value P i (M i) := by
      apply value_col
      intro j l
      exact min_eq_left ((le_top _ l).trans (high_top z).le)
    rw [term,if_pos (show hasRow M i k i from .inl rfl),delta,t,Nat.sub_self,Nat.add_zero,
      if_pos rfl]
  have n : ¬hasRow M i k q := by
    rintro (e|⟨l,t⟩)
    · exact b e
    exact not_lt_of_ge (t.trans (le_top _ l)) (high_top z)
  rw [term,if_neg n,if_neg b]

theorem high_part (z : tailLayer M i ≤ k) :
    part M P i k (q+1) = if i ≤ q then 1 else 0 := by
  unfold part
  simp only [high_term z]
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_iff]

theorem high_layers (z : tailLayer M i ≤ k) :
    layers M P i k = layers M P i (tailLayer M i) + (k - tailLayer M i) := by
  induction z with
  | refl => simp
  | @step j l ih =>
    change tailLayer M i ≤ j at l
    rw [Nat.succ_eq_add_one,layers_next,ih,high_part l,if_pos le_rfl]
    omega

theorem high_mass (z : tailLayer M i ≤ k) :
    mass M P i (key k q) = layers M P i (tailLayer M i) +
      (k - tailLayer M i) + if i ≤ q then 1 else 0 := by
  rw [mass,if_neg key_bot,tier_key,root_key,high_layers z,high_part z]

@[noinline] def lookupProfile (i cut total : Nat)
    (cache : Stored (Nat → Nat → Nat)) : Stored (Label → Nat) :=
  ⟨fun h => if h = ⊥ then 0 else
    let k := tier h
    let q := rootOf h
    if cut ≤ k then total + (k-cut) + if i ≤ q then 1 else 0
    else cache.get k (min q i)⟩

def profile (M : Mat) (P : Totals) (i : Nat) : Stored (Label → Nat) :=
  let cut := tailLayer M i
  lookupProfile i cut (layers M P i cut)
    (tabulate cut (fun _ => i+1) fun k q => mass M P i (key k q))

theorem profile_eq (M : Mat) (P : Totals) (i : Nat) :
    (profile M P i).get = mass M P i := by
  funext h
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · simp [profile,lookupProfile,mass]
  simp only [profile,lookupProfile,tabulate_eq,if_neg key_bot,tier_key,root_key]
  change (if tailLayer M i ≤ k then layers M P i (tailLayer M i) +
      (k-tailLayer M i) + (if i ≤ q then 1 else 0)
    else mass M P i (key k (min q i))) = mass M P i (key k q)
  by_cases t : tailLayer M i ≤ k
  · rw [if_pos t,high_mass t]
  rw [if_neg t]
  rcases Nat.le_total q i with l|l
  · rw [min_eq_left l]
  rw [min_eq_right l]
  simp only [mass,if_neg key_bot,tier_key,root_key,part_past l]

end OneY.Normalization.Machine
