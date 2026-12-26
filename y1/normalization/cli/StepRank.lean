import cli.History

/-! # Every recorded intermediate expression has the input's rank -/
namespace Y1Check
open OneY.Normalization OneY.Numeric OneY.Normalization.Machine OneY.Normalization.Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 3000000

def SameRank (e : Expr) (row : Entry) : Prop :=
  ∃ t : Expr, row.digits = t.values ∧ row.after = length t ∧ rank t = rank e

theorem capture_rank (s : State) (e : Expr) {A : Table}
    (u : Records A s.raw) (g : Edits (code e) A) (n : Nat) : SameRank e (capture n s) := by
  obtain ⟨o,eq⟩ := g.preserve (code_ordered e)
  obtain ⟨t,rfl⟩ := o.represent
  refine ⟨t,?_,u.len,?_⟩
  · simp only [capture,decodeFast_eq,u.len,code_n]
    exact decode_ok u.shows
  rw [code_rank,code_rank] at eq
  exact eq

theorem history_rank (d : Driver) (s : State) (e : Expr) {A : Table}
    (u : Records A s.raw) (g : Edits (code e) A) : ∀ row ∈ history d s, SameRank e row := by
  induction s using states_wf.induction generalizing A with
  | h s ih =>
    have o := (g.preserve (code_ordered e)).1
    rw [history]
    split
    · simp
    rename_i R z
    obtain ⟨B,v,_,t⟩ := d.progress s u o z
    have w : Records B (d.advance s z).raw := by
      change Records B R.cache
      rwa [Sheet.cache_eq]
    intro row a
    rcases List.mem_cons.mp a with rfl|a
    · exact capture_rank _ e w (g.tail t) _
    exact ih _ (d.decreases s z) w (g.tail t) row a

theorem log_rank (base : Bool) (e : Expr) : ∀ row ∈ logOf base e, SameRank e row := by
  rw [logOf,startFast_eq]
  exact history_rank _ _ e (input_ok e) .refl

theorem saved_rank {base : Bool} {e : Expr} {es : Array Entry}
    (ok : (report base e es).mismatch = none) (size : es.size ≤ (report base e es).steps) :
    ∀ row ∈ es.toList, SameRank e row := by
  rw [(report_history base e es).2.2 ok size]
  exact fun row h => log_rank base e row (List.mem_of_mem_take h)

end Y1Check
