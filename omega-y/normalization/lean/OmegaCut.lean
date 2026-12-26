import OmegaAgreement

/-! # Prefix cuts in the open interval below the actual [1,4]

All the facts about gapless child intervals are unconditional. They use
native weak-magma reachability. The last theorem instantiates the cut
by the executable 1-Y reader under local compatibility.
-/
namespace OmegaY.Normalization.Bridge
open Expansion Expansion.Dynamics
open OneY.Normalization.Machine (normalizeLarge normalizeLarge_lt)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def PrefixCut (f : List Nat → Bool) (t : List Nat) : Prop :=
  (∀ p a l, t = p ++ a::l → 0 < a ∧
    ∀ d : Nat, 0 < d → (f (p ++ [d]) = true ↔ d ≤ a)) ∧
  (∀ d : Nat, 0 < d → f (t ++ [d]) = false)

def Exact (f : List Nat → Bool) (t : Initial) : Prop :=
  ∀ p, f p = true ↔ ∃ x : Initial, x.val.val = p ∧ ¬ ltO t x

theorem downward (t : Initial) {y : Expr} (r : Dynamics.Path t.val y) :
    Desc y (seed 2) := by
  rcases r.eq_or_desc with e|h
  · exact e ▸ t.property
  exact h.trans t.property

theorem leading {v : Expr} {p l : List Nat} {a : Nat} (h : v.val = p ++ a::l) : 0 < a := by
  have w : a ∈ v.val := by rw [h];simp
  rcases v.property with e|⟨xs,e,k⟩
  · simp [e] at w
  rw [e,List.mem_cons] at w
  rcases w with rfl|g
  · decide
  exact k _ g

theorem prefixes {f : List Nat → Bool} {t : Initial} (h : Exact f t) :
    PrefixCut f t.val.val := by
  constructor
  · intro p a l eq
    refine ⟨leading eq,fun d pos => ?_⟩
    rw [h]
    constructor
    · rintro ⟨x,m,less⟩
      by_contra! gt
      apply less
      change List.Lex (· < ·) t.val.val x.val.val
      rw [eq,m]
      exact List.Lex.append_left _ (.rel gt) p
    intro b
    let v := Dynamics.take t.val (p.length+1)
    have e : v.val = p ++ [a] := by
      change t.val.val.take (p.length+1) = _
      have pre : List.IsPrefix (p ++ [a]) t.val.val := ⟨l,by simp [eq]⟩
      simpa using (List.prefix_iff_eq_take.mp pre).symm
    have witness : ∃ u : Expr, u.val = p ++ [d] ∧ Dynamics.Path t.val u := by
      rcases b.eq_or_lt with rfl|r
      · exact ⟨v,e,path_take _ _⟩
      obtain ⟨u,g,z⟩ := PTO.lower_to e pos r
      exact ⟨u,g,(path_take _ _).trans (.of_desc z)⟩
    obtain ⟨u,m,w⟩ := witness
    exact ⟨⟨u,downward t w⟩,m,not_lt_of_path w⟩
  · intro d _
    by_contra! e
    obtain ⟨x,q,n⟩ := (h _).mp (by simpa using e)
    apply n
    change List.Lex (· < ·) t.val.val x.val.val
    rw [q]
    simpa using (List.Lex.append_left (· < ·) (show List.Lex (· < ·) [] [d] from .nil) t.val.val)

private theorem word_order (a b : List Nat) : List.Lex (· < ·) a b ↔ ZeroY.SeqLt a b := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _ _
    | rel l => exact .head l
    | cons _ ih => exact .tail _ ih
  intro h
  induction h with
  | nil => exact .nil
  | head h => exact .rel h
  | tail _ _ ih => exact .cons ih

def legal : (p : List Nat) → Decidable (Canonical.Legal p)
  | [] => isTrue (.inl rfl)
  | a::l => by
    have e : Canonical.Legal (a::l) ↔ a = 1 ∧ ∀ u ∈ l, 0 < u := by
      simp [Canonical.Legal]
    exact decidable_of_iff _ e.symm

def test (s : ZeroY.Expr) (p : List Nat) : Bool :=
  letI := legal p
  if h : Canonical.Legal p then
    standard p && decide (List.Lex (· < ·) p [1,4]) &&
      !(decide (List.Lex (· < ·) (normalizeLarge s).values (back ⟨p,h⟩).values))
  else false

theorem test_expr (s : ZeroY.Expr) (x : Expr) :
    test s x.val = true ↔ Desc x (seed 2) ∧ ¬ ry s < ry (read x) := by
  unfold test
  rw [dif_pos x.property]
  have lt : List.Lex (· < ·) x.val [1,4] ↔ Dynamics.Lex x (seed 2) := Iff.rfl
  have ex : List.Lex (· < ·) (normalizeLarge s).values (back x).values ↔
      ry s < ry (read x) := (word_order _ _).trans (normalizeLarge_lt s (read x))
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,standard_iff,lt,in_interval,ex]

theorem test_exact (law : ∀ x : Initial, Shared x.val) (s : ZeroY.Expr) :
    Exact (test s) (toOmega s) := by
  intro p
  by_cases h : Canonical.Legal p
  · let v : Expr := ⟨p,h⟩
    change test s v.val = true ↔ _
    rw [test_expr]
    have equ (x : Initial) : ltO (toOmega s) x ↔ ry s < ry (read x.val) := by
      have a := (in_interval _).mp (toOmega s).property
      have b := (in_interval _).mp x.property
      rw [shared_rank _ (law x),← toOmega_spec]
      have q := lt_iff (toOmega s).val x.val
      rw [(fixed _).mpr a.1,(fixed _).mpr b.1] at q
      exact q
    refine ⟨fun z => ⟨⟨v,z.1⟩,rfl,mt (equ _).mp z.2⟩,?_⟩
    rintro ⟨x,r,n⟩
    have b : v = x.val := Subtype.ext r.symm
    rw [b]
    exact ⟨x.property,mt (equ _).mpr n⟩
  refine iff_of_false ?_ ?_
  · simp [test,h]
  rintro ⟨x,rfl,_⟩
  exact h x.val.property

end OmegaY.Normalization.Bridge

#print axioms OmegaY.Normalization.Bridge.prefixes
#print axioms OmegaY.Normalization.Bridge.test_expr
#print axioms OmegaY.Normalization.Bridge.test_exact
