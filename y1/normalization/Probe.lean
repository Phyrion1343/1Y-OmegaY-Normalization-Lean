import VirtualRank

/-!
# A cofinal sequence that keeps the next lowered seam

The two moves expose the current seam or keep a single virtual copy.
This permits reasoning about arbitrary copy counts by induction on a
natural number, without manipulating lists of mixed copies at once.
-/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {A U X T V D B : Table} {x K g y n : Nat}

theorem Virtual.unique {p : Peak A x K g y} (a : Virtual p V) (b : Virtual p U) :
    V = U := by
  have eq : y+(x-y) = x := Nat.add_sub_of_le (Nat.le_of_lt p.left)
  have h := slide_same a.packed b.packed p.left
    (by rw [eq]; exact a.start.trans b.start.symm)
  exact h.eq a.width b.width

theorem min_width (h : Goes X A) : A.n ≤ X.n+1 := by
  cases h with
  | pop w =>
    rw [take_n]
    omega
  | @copy _ _ x _ _ y n w p t l =>
    rw [take_n,Nat.min_eq_left l]
    have := border_ge x y n
    omega

theorem blank_step (w : A.n = x+1) (b : Blank A x) (h : Goes X A) : X = A.take x := by
  cases h with
  | @pop _ x' w' _ => rw [show x' = x by omega]
  | @copy _ _ x' _ _ _ _ w' p =>
    have e : x' = x := by omega
    subst x'
    exact False.elim (b p.bit)

inductive Opened : Table → Table → Table → Prop
  | pop {A : Table} {x : Nat} (w : A.n = x+1) (b : Blank A x) : Opened A (A.take x) A
  | copy {A V : Table} {x K g y} (w : A.n = x+1) (p : Peak A x K g y)
      (v : Virtual p V) : Opened A p.down V

namespace Opened
theorem unique (a : Opened A D V) (b : Opened A T U) : D = T ∧ V = U := by
  cases a with
  | @pop x w blank =>
    cases b with
    | @pop x' w' _ => rw [show x' = x by omega]; exact ⟨rfl,rfl⟩
    | @copy _ x' _ _ _ w' p =>
      have : x' = x := by omega
      subst x'
      exact False.elim (blank p.bit)
  | @copy _ x _ _ _ w p v =>
    cases b with
    | @pop x' w' blank =>
      have : x' = x := by omega
      subst x'
      exact False.elim (blank p.bit)
    | @copy _ x' _ _ _ w' q u =>
      have : x' = x := by omega
      subst x'
      obtain ⟨rfl,rfl,rfl⟩ := p.unique q
      exact ⟨rfl,v.unique u⟩

theorem exists_of_pos (h : 0 < A.n) : ∃ D V, Opened A D V := by
  have w : A.n = A.n-1+1 := by omega
  rcases split_last A (A.n-1) with b | ⟨K,g,y,p⟩
  · exact ⟨_,_,.pop w b⟩
  · obtain ⟨V,t⟩ := p.virtual_exists
    exact ⟨_,_,.copy w p t⟩

theorem pos (a : Opened A D V) : 0 < A.n := by cases a <;> omega
theorem remains (a : Opened A D V) : 0 < V.n := by
  cases a with
  | pop w => omega
  | copy w p v => rw [v.width]; omega

theorem front (a : Opened A D V) : D.rho < A.rho := by
  cases a with
  | pop w b => exact step_lt (.pop w b)
  | copy w p v => exact desc_lt (p.desc w)

theorem next (a : Opened A D V) : V.rho = A.rho := by
  cases a with
  | pop => rfl
  | copy w p v => exact v.equal w

theorem cover (a : Opened A D V) (b : Goes X A) :
    X.rho ≤ D.rho ∨ A.n < V.n ∧ Goes X V := by
  cases a with
  | pop w g =>
    left; rw [blank_step w g b]
  | @copy _ x _ _ _ w p v =>
    rcases v.all_steps w b with rfl|c
    · have e : V.take x = p.down.take x :=
        take_eq ((v.start.restrict (Nat.le_succ _)).trans (take_same _ _).symm)
          (by rw [v.width]; omega) (by rw [take_n,p.down_n]; omega)
      rw [e]
      exact .inl (take_le _ _)
    · exact .inr ⟨by rw [v.width]; have := p.left; omega,c⟩

end Opened

noncomputable def openPair (A : Table) : Table × Table := by
  classical
  exact if h : 0 < A.n then
    let e := Opened.exists_of_pos h
    (e.choose,e.choose_spec.choose)
  else (A,A)

noncomputable def front (A : Table) := A.openPair.1
noncomputable def keep (A : Table) := A.openPair.2

theorem opened (h : 0 < A.n) : Opened A A.front A.keep := by
  unfold front keep openPair
  rw [dif_pos h]
  exact (Opened.exists_of_pos h).choose_spec.choose_spec

theorem Opened.eq (a : Opened A D V) : A.front = D ∧ A.keep = V :=
  (opened a.pos).unique a

noncomputable def probe (A : Table) : Nat → Table
  | 0 => A.front
  | n+1 => A.keep.probe n

theorem probe_lt (h : 0 < A.n) (n : Nat) : (A.probe n).rho < A.rho := by
  induction n generalizing A with
  | zero => exact (opened h).front
  | succ n ih =>
    have e := opened h
    rw [probe]
    exact lt_of_lt_of_eq (ih e.remains) e.next

theorem probe_cover (b : Goes X A) : ∃ n, X.rho ≤ (A.probe n).rho := by
  generalize t : X.n+1-A.n = m
  induction m using Nat.strongRecOn generalizing A with
  | ind m ih =>
    obtain ⟨x,w⟩ := step_width b
    have a := opened (show 0 < A.n by omega)
    rcases a.cover b with p|⟨v,e⟩
    · exact ⟨0,p⟩
    · have := min_width e
      obtain ⟨n,h⟩ := ih (X.n+1-A.keep.n) (by omega) e rfl
      exact ⟨n+1,h⟩

theorem le_of_probes {o : Ordinal.{0}} (h : ∀ n, (A.probe n).rho < o) : A.rho ≤ o := by
  apply le_of_children
  intro X b
  obtain ⟨n,s⟩ := probe_cover b
  exact lt_of_le_of_lt s (h n)

end OneY.Normalization.Table
