import AlgoCuts

/-! # Polynomial degree bounds inside one uninterrupted layer interval -/
namespace OneY.Normalization.Machine
open Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W G : Table} {i j k q d t u v x y a b c r m n L K J H g s z : Nat}
variable {h h' : Label} {C D : Col} {M N : Mat}
open Finset
variable {P R : Totals}

/-- Each layer contributes a polynomial of degree at most the
source column. The mass through an entire prefix of layers has at
most one additional degree. -/
def SmoothMass (P : Totals) (a d i : Nat) :=
  ∀ q, Smooth d (i+1) (fun t => (P i (key (a+t) q) : Int))

theorem partial_value (v : Clear (cuts M n) a (a+d)) (l : i < n) (z : 1 < d)
    (g : ∀ j < i, SmoothMass P a d j) (q : Nat) :
    Smooth d i (fun t => (value P i (clip (M i) (key (a+t) q)) : Int)) := by
  let F := fun j t => P j (min (M i j) (key (a+t) q))
  have e : ∀ j < i, Smooth d i (fun t => (F j t : Int)) := by
    intro j b
    rcases v.range l b z with y|y
    · refine (Smooth.constant d i (P j (M i j))).congr ?_
      intro t r
      simp only [F,min_eq_left (y t r q).le]
    refine ((g j b q).mono (Nat.succ_le_of_lt b)).congr ?_
    intro t r
    simp only [F,min_eq_right (y t r q).le]
  refine ((Smooth.constant d i 1).add (Smooth.sumNat (F:=F) e)).congr ?_
  intro t _
  simp only [value,clip,F,Nat.cast_add,Nat.cast_one]

theorem smooth_term (w : Weights M P i) (v : Clear (cuts M n) a (a+d)) (l : i < n)
    (g : ∀ j < i, SmoothMass P a d j) (q : Nat) :
    Smooth d i (fun t => (term M P i (a+t) q : Int)) := by
  rcases Nat.lt_or_ge 1 d with z|z
  case inr => exact Smooth.short (by omega)
  by_cases p : hasRow M i a q
  · have h := partial_value v l z g q
    refine ((Smooth.constant d i 1).add
      ((Smooth.constant d i (value P i (M i))).sub h)).congr ?_
    intro t y
    have b := (v.row l z y).mpr p
    rw [term,if_pos b,delta,Nat.cast_add,Nat.cast_one,Nat.cast_sub (w.clip_le le_rfl)]
  refine (Smooth.constant d i 0).congr ?_
  intro t y
  rw [term,if_neg (mt (v.row l z y).mp p),Nat.cast_zero]

theorem smooth_layers (e : Smooth d i (fun t => (part M P i (a+t) (i+1) : Int))) :
    Smooth d (i+1) (fun t => (layers M P i (a+t) : Int)) := by
  rw [Smooth]
  refine (e.restrict (Nat.sub_le d 1)).congr ?_
  intro t _
  rw [diff,← Nat.add_assoc,layers_next,Nat.cast_add]
  omega

theorem smooth_profile (w : Weights M P n) (v : Clear (cuts M n) a (a+d)) (l : i < n) :
    (∀ b, Smooth d i (fun t => (part M P i (a+t) b : Int))) ∧ SmoothMass P a d i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have g := fun j (e : j < i) => (ih j e (Nat.lt_trans e l)).2
    have e : ∀ b, Smooth d i (fun t => (part M P i (a+t) b : Int)) := by
      intro b
      exact Smooth.sumNat (F:=fun q t => term M P i (a+t) q)
        (fun q _ => smooth_term (w.trim l.le) v l g q)
    refine ⟨e,?_⟩
    intro q
    refine ((smooth_layers (e (i+1))).add (e (q+1)).up).congr ?_
    intro t _
    rw [w.label l,Nat.cast_add]

theorem smooth_part (w : Weights M P i) (v : Clear (cuts M (i+1)) a (a+d)) (b : Nat) :
    Smooth d i (fun t => (part M P i (a+t) b : Int)) := by
  have u : Clear (cuts M i) a (a+d) := by
    intro t h
    obtain ⟨s,l,g⟩ := List.mem_flatMap.mp h
    exact v t (List.mem_flatMap.mpr
      ⟨s,List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp l)),g⟩)
  have g := fun j (e : j < i) => (smooth_profile w u e).2
  exact Smooth.sumNat (F:=fun q t => term M P i (a+t) q)
    (fun q _ => smooth_term w v (Nat.lt_succ_self _) g q)

#print axioms smooth_part

end OneY.Normalization.Machine
