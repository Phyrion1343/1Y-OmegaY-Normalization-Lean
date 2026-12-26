import ScaleAlgoCross

/-!
Weighted initial segments. Only the finite exceptional addresses must be sorted. The residual unit tail is produced with one range.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
variable {P' V' : Weights}
open Finset
abbrev Cost := Addr → Nat

def spend (f : Cost) : List Addr → Nat → List Addr × Nat
  | [],a => ([],a)
  | h :: t,a =>
    if a = 0 then ([],0) else
    let r := spend f t (a-f h)
    (h :: r.1,r.2)

def heads (i n : Nat) : List Addr := (List.range n).map (Addr.sky.tip i)

def reachKeys (f : Cost) (i : Nat) (L : List Addr) (a : Nat) :=
  let z := spend f L a
  z.1 ++ heads i z.2

variable {f' : Cost} {L' J' G' : List Addr}

theorem spend_zero (L : List Addr) (f : Cost) : spend f L 0 = ([],0) := by
  cases L <;> simp [spend]

theorem spend_le (L : List Addr) (f : Cost) (a : ℕ) : (spend f L a).2 ≤ a := by
  induction L generalizing a with
  | nil => exact le_refl _
  | cons h L ih =>
    rw [spend];split
    · exact Nat.zero_le _
    exact (ih _).trans (Nat.sub_le _ _)

theorem spend_append (f : Cost) (L W : List Addr) (a : Nat) :
    spend f (L ++ W) a =
      let p := spend f L a
      let q := spend f W p.2
      (p.1 ++ q.1,q.2) := by
  induction L generalizing a with
  | nil => simp [spend]
  | cons h L ih =>
    rw [List.cons_append,spend,spend]
    split
    · simp [spend_zero]
    rw [ih];rfl

theorem spend_full (v : (L'.map f').sum < a) :
    spend f' L' a = (L',a-(L'.map f').sum) := by
  induction L' generalizing a with
  | nil => simp [spend]
  | cons h L ih =>
    rw [List.map_cons,List.sum_cons] at v ⊢
    rw [spend,if_neg (by omega),ih (show (L.map f').sum < a - f' h by omega),
      Nat.sub_sub]

theorem spend_stop (h : Addr) (v : (L'.map f').sum < a)
    (u : a ≤ (L'.map f').sum + f' h) (W : List Addr) :
    spend f' (L' ++ h :: W) a = (L' ++ [h],0) := by
  rw [spend_append,spend_full v]
  dsimp only
  rw [spend,if_neg (by omega),Nat.sub_eq_zero_of_le (show a - _ ≤ f' h by omega),
    spend_zero]

theorem spend_ones (f : Cost) (L : List Addr) (w : ∀ h ∈ L, f h = 1)
    (l : a ≤ L.length) : spend f L a = (L.take a,0) := by
  induction L generalizing a with
  | nil => have : a = 0 := by simpa using l
           subst a;simp [spend]
  | cons h L ih =>
    cases a with
    | zero => simp [spend_zero]
    | succ a =>
      simp [spend,w h List.mem_cons_self,ih (fun _ b => w _ (List.mem_cons_of_mem h b))
        (a:=a) (by simpa using l)]

theorem reachKeys_eq (f : Cost) (L : List Addr) (l : a ≤ n)
    (w : ∀ d, f (.tip .sky i d) = 1) :
    reachKeys f i L a = (spend f (L ++ heads i n) a).1 := by
  have m : (spend f L a).2 ≤ (heads i n).length := by
    simpa [heads] using (spend_le L f a).trans l
  have e : ∀ h ∈ heads i n, f h = 1 := by
    intro h y
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp y
    exact w d
  rw [spend_append]
  dsimp only
  rw [spend_ones f _ e m,heads,←List.map_take,List.take_range,min_eq_left ((spend_le L f a).trans l)]
  rfl

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.reachKeys_eq
