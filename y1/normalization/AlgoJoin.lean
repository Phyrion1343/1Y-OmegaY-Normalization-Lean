import AlgoWindow

/-! # Combining fitted intervals and the linear tail -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

def Window.join (c : Nat) (U V : Window) : Window :=
  ⟨U.total + V.total,fun k q => if k < c then U.ask k q else U.total + V.ask k q⟩

theorem Covers.join {U V : Window} (u : Covers M P i a c U) (v : Covers M P i c b V) :
    Covers M P i a b (.join c U V) := by
  constructor
  · simp only [Window.join,← Nat.add_assoc,u.1,v.1]
  intro k l e q
  by_cases h : k < c
  · simp only [Window.join,if_pos h,u.2 k l h q]
  simp only [Window.join,if_neg h,← Nat.add_assoc,u.1,v.2 k (Nat.le_of_not_lt h) e q]

/-- Split only at interior cuts. Duplicates, unsorted cuts and
cuts at the endpoints are all permitted. -/
def partition (M : Mat) (P : Totals) (i : Nat) : List Nat → Nat → Nat → Window
  | [], a, b => window M P i a b
  | c :: cs, a, b =>
    if a < c ∧ c < b then
      .join c (partition M P i cs a c) (partition M P i cs c b)
    else partition M P i cs a b

def Includes (M : Mat) (i : Nat) (cs : List Nat) (a b : Nat) : Prop :=
  ∀ t ∈ cuts M (i+1), a < t → t < b → t ∈ cs

theorem covers_partition (w : Weights M P i) (cs : List Nat) (s : a ≤ b)
    (h : Includes M i cs a b) : Covers M P i a b (partition M P i cs a b) := by
  induction cs generalizing a b with
  | nil =>
    apply covers_window w s
    intro t u l
    exact Nat.le_of_not_lt fun e => List.not_mem_nil (h t u l e)
  | cons c cs ih =>
    rw [partition]
    split
    · rename_i e
      apply Covers.join
      · apply ih e.1.le
        intro t u l f
        exact (List.mem_cons.mp (h t u l (Nat.lt_trans f e.2))).resolve_left f.ne
      apply ih e.2.le
      intro t u l f
      exact (List.mem_cons.mp (h t u (Nat.lt_trans e.1 l) f)).resolve_left l.ne'
    rename_i e
    apply ih s
    intro t u l f
    exact (List.mem_cons.mp (h t u l f)).resolve_left fun eq => e (eq ▸ ⟨l,f⟩)

def compressed (M : Mat) (P : Totals) (i : Nat) : Stored (Label → Nat) :=
  let cut := tailLayer M i
  let W := partition M P i (cuts M (i+1)) 0 cut
  lookupProfile i cut W.total ⟨W.ask⟩

theorem compressed_eq (w : Weights M P i) : (compressed M P i).get = mass M P i := by
  have g := covers_partition w (cuts M (i+1)) (Nat.zero_le (tailLayer M i))
    (fun _ u _ _ => u)
  unfold Covers at g
  rw [show layers M P i 0 = 0 by simp [layers],Nat.zero_add] at g
  funext h
  rcases label_cases h with rfl|⟨k,q,rfl⟩
  · simp [compressed,lookupProfile,mass]
  simp only [compressed,lookupProfile,if_neg key_bot,tier_key,root_key]
  let U := partition M P i (cuts M (i+1)) 0 (tailLayer M i)
  change (if tailLayer M i ≤ k then U.total + (k-tailLayer M i) + (if i ≤ q then 1 else 0)
    else U.ask k (min q i)) = mass M P i (key k q)
  dsimp only [U]
  by_cases t : tailLayer M i ≤ k
  · rw [if_pos t,g.1,high_mass t]
  have e := g.2 k (Nat.zero_le _) (Nat.lt_of_not_le t) (min q i)
  rw [Nat.zero_add] at e
  rw [if_neg t,e]
  rcases Nat.le_total q i with l|l
  · rw [min_eq_left l]
  rw [min_eq_right l]
  simp only [mass,if_neg key_bot,tier_key,root_key,part_past l]

#print axioms compressed_eq

end OneY.Normalization.Machine
