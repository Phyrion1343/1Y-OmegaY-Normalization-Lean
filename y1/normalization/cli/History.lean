import cli.Replay

/-! # The replay checks a prefix of the actual edit history

The mathematical history may be much longer than the saved prefix.
The checker does not construct this whole list.
-/
namespace Y1Check
open OneY.Normalization OneY.Numeric OneY.Normalization.Machine OneY.Normalization.Table
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 3000000

def capture (before : Nat) (s : State) : Entry :=
  ⟨before,s.raw.n,decodeFast s.raw.cols s.raw.n⟩

def history (d : Driver) (s : State) : List Entry :=
  match h : d.tick s with
  | none => []
  | some _ =>
    let next := d.advance s h
    capture s.raw.n next :: history d next
termination_by s
decreasing_by exact d.decreases s h

def widest (rows : List Entry) (init : Nat) := rows.foldl (fun m e => max m e.after) init

def agrees (entries : Array Entry) (n : Nat) (rows : List Entry) :=
  ∀ j, j < rows.length → ∀ e, entries[n+j]? = some e → rows[j]? = some e

theorem inspect_ok {entries : Array Entry} {n before : Nat} {s : State} {bad : Option Nat}
    (h : inspect entries n before s bad = none) :
    bad = none ∧ ∀ e, entries[n]? = some e → capture before s = e := by
  unfold inspect at h
  split at h
  · subst bad
    contradiction
  rename_i b
  have x : bad = none := by cases bad <;> simp_all
  refine ⟨x,?_⟩
  intro e eq
  rw [eq] at h
  dsimp only at h
  split at h
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    obtain ⟨⟨ha,hb⟩,hc⟩ := yes
    cases e
    dsimp only at ha hb hc
    subst_vars
    rfl
  contradiction

theorem replay_meta (d : Driver) (entries : Array Entry) (s : State) (n peak : Nat)
    (bad : Option Nat) :
    let r := replay d entries s n peak bad
    let rows := history d s
    r.steps = n + rows.length ∧ r.peak = widest rows peak ∧
      (r.mismatch = none → bad = none ∧ agrees entries n rows) := by
  induction s using states_wf.induction generalizing n peak bad with
  | h s ih =>
    dsimp only
    rw [replay,history]
    split
    · rename_i e
      split
      · simp [widest,agrees]
      rename_i _ f
      cases e.symm.trans f
    rename_i R e
    split
    · rename_i f
      cases e.symm.trans f
    rename_i _ f
    obtain rfl := Option.some.inj (f.symm.trans e)
    let t := d.advance s e
    have w := ih t (d.decreases s e) (n+1) (max peak t.raw.n) (inspect entries n s.raw.n t bad)
    obtain ⟨a,b,c⟩ := w
    refine ⟨a.trans ?_,b,?_⟩
    · rw [List.length_cons,Nat.add_right_comm,Nat.add_assoc]
    intro ok
    obtain ⟨q,r⟩ := c ok
    obtain ⟨x,y⟩ := inspect_ok q
    refine ⟨x,?_⟩
    intro j l row f
    cases j with
    | zero => exact congrArg some (y _ f)
    | succ j =>
      rw [List.length_cons] at l
      have g : entries[n+1+j]? = some row := by rwa [Nat.add_right_comm,Nat.add_assoc]
      exact r j (Nat.lt_of_succ_lt_succ l) row g

theorem prefix_of_agrees {es : Array Entry} {rows : List Entry}
    (a : agrees es 0 rows) (b : es.size ≤ rows.length) :
    es.toList = rows.take es.size := by
  apply List.ext_getElem?
  intro j
  by_cases e : j < es.size
  · have z := a j (lt_of_lt_of_le e b) es[j] (by simp [e])
    rw [List.getElem?_take_of_lt e,z]
    simp [e]
  · simp [e]

def logOf (base : Bool) (e : Expr) : List Entry :=
  history accelerated (startFast e (if base then 0 else 2048 + 64 * length e))

theorem report_history (base : Bool) (e : Expr) (es : Array Entry) :
    let r := report base e es
    let rows := logOf base e
    r.steps = rows.length ∧ r.peak = widest rows (length e) ∧
      (r.mismatch = none → es.size ≤ r.steps → es.toList = rows.take es.size) := by
  have b := replay_meta accelerated es (startFast e (if base then 0 else 2048 + 64 * length e))
    0 (length e) none
  simp only [Nat.zero_add] at b
  refine ⟨b.1,b.2.1,fun h l => prefix_of_agrees (b.2.2 h).2 ?_⟩
  exact le_trans l b.1.le

end Y1Check
