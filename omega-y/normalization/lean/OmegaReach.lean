import OmegaNormal

/-! # A finite, verified test for native reachability and generatedness

At a first difference we can lower the larger digit to one above the
target. Expanding it with as many copies as the remaining target length
(including that digit) agrees at one more position. One recursive call
therefore consumes at least one target digit. The test needs no rank oracle
and only calls the native weak-magma expansion.
-/
namespace OmegaY.Normalization
open Expansion Expansion.Dynamics
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {s t a : Expr}

theorem not_lt_of_path (h : Dynamics.Path s t) : ¬ Dynamics.Lex s t := by
  intro l
  rcases h.eq_or_desc with e|d
  · subst t; exact lex_asymm l l
  · exact lex_asymm l (desc_lex d)

theorem from_intermediate (a1 : Dynamics.Path s a) (gt : Dynamics.Lex t a) :
    Dynamics.Path s t ↔ Dynamics.Path a t := by
  refine ⟨fun g => ?_,a1.trans⟩
  exact .of_desc ((descendants_order_iff_of_wellFounded omegaY_step_wellFounded g a1).mp gt)

private theorem lex_extend {l r : List Nat} (e : List.Lex (· < ·) l r) (len : r.length ≤ l.length)
    (v : List Nat) : List.Lex (· < ·) (l ++ v) r := by
  induction e with
  | nil => simp at len
  | rel h => exact .rel h
  | cons h ih => exact .cons (ih (Nat.le_of_succ_le_succ len))

theorem long_branch {n : Nat} (d : Desc t s) (h : t.val.length ≤ (Dynamics.next s n).val.length) :
    Dynamics.Path (Dynamics.next s n) t := by
  rcases (Dynamics.Path.of_desc d).eq_or_first_step with e|⟨y,⟨_,m,rfl⟩,p⟩
  · exact ((desc_lt d).ne (congrArg rank e)).elim
  rcases Nat.le_total m n with l|l
  · exact (earlier_branch s l).trans p
  rcases lex_trichotomy t (Dynamics.next s n) with r|eq|r
  · exact (from_intermediate (.single s n) r).mp (.of_desc d)
  · rw [eq]; exact .refl _
  obtain ⟨tail,u⟩ := next_prefix s l
  apply False.elim
  apply not_lt_of_path p
  unfold Dynamics.Lex
  rw [← u]
  exact lex_extend r h tail

def runValues (w : List Nat) (n : Nat) : List Nat :=
  match expand w n with
  | .ok z => z
  | .error _ => []

theorem run_correct (s : Expr) (n : Nat) :
    runValues s.val n = (Dynamics.next s n).val := by
  simp [runValues,next_run]

private theorem positive {p xs : List Nat} {x : Nat} (e : t.val = p ++ x::xs) : 0 < x := by
  have v : x ∈ t.val := by rw [e]; simp
  rcases t.property with h|⟨ys,h,g⟩
  · simp [h] at v
  rw [h,List.mem_cons] at v
  rcases v with rfl|l
  · decide
  exact g x l

private theorem raised {p ys : List Nat} {x y : Nat}
    (h : s.val = p ++ y::ys) (k : x < y) :
    ∃ g : Expr, g.val = p ++ [x+1] ∧ Dynamics.Path s g := by
  let a := Dynamics.take s (p.length+1)
  have e : a.val = p ++ [y] := by
    change s.val.take (p.length+1) = _
    have pre : List.IsPrefix (p ++ [y]) s.val := ⟨ys,by simp [h]⟩
    simpa using (List.prefix_iff_eq_take.mp pre).symm
  rcases (Nat.succ_le_of_lt k).eq_or_lt with f|l
  · exact ⟨a,by rw [e,← f],path_take _ _⟩
  obtain ⟨g,hg,d⟩ := PTO.lower_to e (Nat.succ_pos x) l
  exact ⟨g,hg,(path_take _ _).trans (.of_desc d)⟩

theorem reduce {p xs ys : List Nat} {x y : Nat} (h : s.val = p ++ y::ys)
    (e : t.val = p ++ x::xs) (k : x < y) :
    ∃ z : Expr, (Dynamics.Path s t ↔ Dynamics.Path z t) ∧
      z.val = (p ++ [x]) ++
        (runValues (p ++ [x+1]) (xs.length+1)).drop (p ++ [x]).length := by
  obtain ⟨g,v,path⟩ := raised h k
  have gt : Dynamics.Lex t g := by
    unfold Dynamics.Lex
    rw [e,v]
    exact List.Lex.append_left _ (.rel (Nat.lt_succ_self x)) p
  have l : 1 < x+1 := Nat.succ_lt_succ (positive e)
  have run := next_run g (xs.length+1)
  rw [v] at run
  obtain ⟨d⟩ := PTO.prepare_word (v ▸ g.property) l
  let z := Dynamics.next g (xs.length+1)
  have len : t.val.length ≤ z.val.length := by
    have a := d.expand_length l (Nat.succ_pos _) run
    have b := d.root_before_last
    have c : xs.length.succ ≤ xs.length.succ*(p.length-d.root.column) :=
      Nat.le_mul_of_pos_right _ (by omega)
    change _ ≤ (Dynamics.next _ _).val.length
    rw [a,e,List.length_append,List.length_cons]
    omega
  have pre : List.IsPrefix (p ++ [x]) z.val := by
    simpa using d.decremented_prefix_of_expand l (Nat.succ_pos _) run
  refine ⟨z,(from_intermediate path gt).trans ?_,?_⟩
  · refine ⟨fun w => long_branch ?_ len,(Dynamics.Path.single g _).trans⟩
    exact (descendants_order_iff_of_wellFounded omegaY_step_wellFounded w (.refl g)).mp gt
  · rw [← v,run_correct]
    change z.val = _ ++ z.val.drop _
    calc
      z.val = z.val.take (p ++ [x]).length ++ z.val.drop (p ++ [x]).length :=
        (List.take_append_drop _ _).symm
      _ = _ := by rw [← (List.prefix_iff_eq_take.mp pre)]

def scan (p : List Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys =>
    if x = y then scan (p ++ [x]) xs ys
    else if x < y then
      scan (p ++ [x]) xs ((runValues (p ++ [x+1]) (xs.length+1)).drop (p ++ [x]).length)
    else false

theorem scan_correct (p xs ys : List Nat) (h : s.val = p ++ ys) (e : t.val = p ++ xs) :
    scan p xs ys = true ↔ Dynamics.Path s t := by
  induction xs generalizing s ys p with
  | nil =>
    have q : Dynamics.take s p.length = t := by
      apply Subtype.ext
      change s.val.take p.length = _
      simp [h,e]
    exact iff_of_true rfl (q ▸ path_take s p.length)
  | cons x xs ih =>
    cases ys with
    | nil =>
      have l : Dynamics.Lex s t := by
        unfold Dynamics.Lex
        rw [h,e]
        exact List.Lex.append_left _ .nil p
      exact iff_of_false (by simp [scan]) (fun b => not_lt_of_path b l)
    | cons y ys =>
      rw [scan]
      by_cases eq : x = y
      · subst y
        rw [if_pos rfl]
        exact ih (s:=s) (p ++ [x]) ys (by simpa using h) (by simpa using e)
      rw [if_neg eq]
      by_cases l : x < y
      · rw [if_pos l]
        obtain ⟨z,u,w⟩ := reduce h e l
        rw [u]
        exact ih _ _ w (by simpa using e)
      rw [if_neg l]
      have d : Dynamics.Lex s t := by
        unfold Dynamics.Lex
        rw [h,e]
        exact List.Lex.append_left _ (.rel (by omega : y < x)) p
      exact iff_of_false (by decide) (fun b => not_lt_of_path b d)

def reachable (source target : List Nat) : Bool := scan [] target source

theorem reachable_iff (s t : Expr) :
    reachable s.val t.val = true ↔ Dynamics.Path s t := scan_correct [] _ _ rfl rfl

def start (xs : List Nat) := xs[1]?.getD 0
def standard (xs : List Nat) := reachable [1,start xs+2] xs

theorem start_gt (s : Expr) : Dynamics.Lex s (seed (start s.val)) := by
  unfold Dynamics.Lex
  change List.Lex _ s.val [1,start s.val+2]
  rcases s.property with e|⟨l,e,_⟩
  · rw [e]; exact .nil
  rw [e]
  cases l with
  | nil => exact .cons .nil
  | cons a l =>
    apply List.Lex.cons
    exact .rel (show a < a+2 by omega)

theorem standard_iff (s : Expr) : standard s.val = true ↔ Generated s := by
  change reachable (seed (start s.val)).val s.val = true ↔ _
  rw [reachable_iff]
  refine ⟨fun p => ⟨_,p⟩, fun g => ?_⟩
  exact .of_desc ((generated_order_iff omegaY_step_wellFounded
    ⟨s,g⟩ ⟨_,generated_seed _⟩).mp (start_gt s))

end OmegaY.Normalization

#print axioms OmegaY.Normalization.reachable_iff
#print axioms OmegaY.Normalization.standard_iff
