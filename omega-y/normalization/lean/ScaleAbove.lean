import ScaleReturns

/-!
A larger legal word reaches any given smaller standard word, even outside the generated family.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Expansion Expansion.Dynamics
variable {s t : Expr} {A B : Table} {i j k m n x : ℕ}
theorem path_of_comes (a : Table.Comes (code s) (code t)) : Dynamics.Path t s := by
  have aux {B : Table} (d : Table.Desc B (code t)) : ∃ v, Dynamics.Desc v t ∧ B = code v := by
    clear a
    generalize h : code t = C at d
    induction d generalizing t with
    | single e =>
      rw [← h] at e
      obtain ⟨v,u,rfl⟩ := table_step e
      exact ⟨v,.single u,rfl⟩
    | tail _ e ih =>
      rw [← h] at e
      obtain ⟨v,u,rfl⟩ := table_step e
      obtain ⟨w,p,c⟩ := ih (t:=v) rfl
      exact ⟨w,.tail p u,c⟩
  rcases a with e|e
  · rw [code_injective e]; exact .refl _
  obtain ⟨v,p,c⟩ := aux e
  rw [code_injective c]
  exact .of_desc p

theorem comes_of_path (p : Dynamics.Path t s) : Table.Comes (code s) (code t) := by
  induction p with
  | refl => exact .refl _
  | tail _ n b ih => exact Table.Comes.trans (.inr (.single (step_table ⟨b,n,rfl⟩))) ih

theorem lex_longer {l r : List Nat} (e : List.Lex (· < ·) l r) (len : r.length ≤ l.length)
    (v : List Nat) : List.Lex (· < ·) (l ++ v) r := by
  induction e with
  | nil => simp at len
  | rel h => exact .rel h
  | cons h ih => exact .cons (ih (Nat.le_of_succ_le_succ len))

theorem short_lex (ys : j < len s) (yt : j < len t)
    (c : (code s).Same (code t) j) (b : Table.Short (code s) j (code t) j j) :
    Dynamics.Lex s t := by
  let a := Table.take_same (code s) (j+1)
  let d := Table.take_same (code t) (j+1)
  have h : Table.Desc (code (Dynamics.take s (j+1))) (code (Dynamics.take t (j+1))) := by
    rw [code_take,code_take]
    exact Table.desc_last ((code_order _).take _) (by rw [Table.take_n,code_n,min_eq_left ys])
      (((a.restrict (Nat.le_succ _)).trans c).trans (d.symm.restrict (Nat.le_succ _)))
      (Table.Short.change_right (a.symm.short b) d)
      (by rw [Table.take_n,code_n,min_eq_left yt])
  have p := path_of_comes (.inr h)
  have l := desc_lex (p.eq_or_desc.resolve_left
    (fun e => (Table.desc_lt h).ne (congrArg (Table.rho ∘ code) e)))
  change List.Lex _ (s.val.take (j+1)) (t.val.take (j+1)) at l
  have r := List.Lex.append_right _ (t.val.drop (j+1)) (lex_longer l (by
    rw [List.length_take,List.length_take,min_eq_left yt,min_eq_left ys]) (s.val.drop (j+1)))
  rwa [List.take_append_drop,List.take_append_drop] at r

theorem reaches_standard_iff (gs : Generated s) :
    Dynamics.Path t s ↔ ¬ Dynamics.Lex t s := by
  refine ⟨not_lt_of_path,fun l => ?_⟩
  rcases Table.first_difference (code s) (code t) (min (len s) (len t)) with a|⟨j,hj,c,u⟩
  · rcases Nat.le_total (len s) (len t) with h|h
    · rw [min_eq_left h] at a
      have eq : Dynamics.take t (len s) = s := code_injective (by
        rw [code_take]; exact Table.take_eq a.symm (by simpa) (code_n s))
      exact eq ▸ path_take _ _
    rw [min_eq_right h] at a
    have eq : Dynamics.take s (len t) = t := code_injective (by
      rw [code_take];exact Table.take_eq a (by simpa) (code_n t))
    have r : Dynamics.Path s t := eq ▸ path_take s (len t)
    rcases lex_trichotomy t s with e|e|e
    · exact (l e).elim
    · rw [e];exact .refl _
    exact (not_lt_of_path r e).elim
  obtain ⟨vs,vt⟩ := lt_min_iff.mp hj
  rcases u with u|u
  case inr => exact (l (short_lex vt vs c.symm u)).elim
  obtain ⟨i,g,b,_⟩ := u.witness
  obtain ⟨G,P,y,p⟩ := (code_order s).rise (by omega : 0 < j) (by simpa)
  have reach := ((return_iff _).mpr gs).reached (code_order s) p
  have c' := (Table.take_same (code t) (j+1)).restrict (Nat.le_succ _)
  have a := p.below (c'.trans c.symm) (Table.Short.change_right u (Table.take_same _ _))
    ((code_order t).take _) (Nat.min_eq_left (by rw [code_n]; exact vt))
  have z := reach.trans a
  rw [← code_take] at z
  exact (path_take t _).trans (path_of_comes z)

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.reaches_standard_iff
