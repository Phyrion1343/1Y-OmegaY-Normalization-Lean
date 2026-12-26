import ScaleMixed

/-!
Cofinality by successively retaining the last seam. A relation stable at the front and after one copy gives rank comparison.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
theorem Virtual.unique {p : Peak A x P y} (a : Virtual p V) (b : Virtual p U) :
    V = U := by
  have eq : y+(x-y) = x := Nat.add_sub_of_le (Nat.le_of_lt p.left)
  have h := slide_same a.packed b.packed p.left.le
    (by rw [eq]; exact a.start.trans b.start.symm)
  exact h.eq a.width b.width

theorem min_width (h : Goes X A) : A.n ≤ X.n+1 := h.minimal

theorem blank_step (w : A.n = x+1) (b : Blank A x) (h : Goes X A) : X = A.take x := by
  cases h with
  | @pop _ x' w' _ => rw [show x' = x by omega]
  | @copy _ _ x' _ _ _ w' p =>
    have e : x' = x := by omega
    subst x'
    exact False.elim (b p.bit)

inductive Opened : Table → Table → Table → Prop
  | pop {A : Table} {x : Nat} (w : A.n = x+1) (b : Blank A x) : Opened A (A.take x) A
  | copy {A V : Table} {x P y} (w : A.n = x+1) (p : Peak A x P y)
      (v : Virtual p V) : Opened A p.down V

namespace Opened
theorem unique (a : Opened A D V) (b : Opened A T U) : D = T ∧ V = U := by
  cases a with
  | @pop x w blank =>
    cases b with
    | @pop x' w' _ => rw [show x' = x by omega]; exact ⟨rfl,rfl⟩
    | @copy _ x' _ _ w' p =>
      have : x' = x := by omega
      subst x'
      exact False.elim (blank p.bit)
  | @copy _ x _ _ w p v =>
    cases b with
    | @pop x' w' blank =>
      have : x' = x := by omega
      subst x'
      exact False.elim (blank p.bit)
    | @copy _ x' _ _ w' q u =>
      have : x' = x := by omega
      subst x'
      obtain ⟨rfl,rfl⟩ := p.unique q
      exact ⟨rfl,v.unique u⟩

theorem exists_of_pos (h : 0 < A.n) : ∃ D V, Opened A D V := by
  have w : A.n = A.n-1+1 := by omega
  rcases split_last A (A.n-1) with b | ⟨K,y,p⟩
  · exact ⟨_,_,.pop w b⟩
  · obtain ⟨V,t,_⟩ := p.virtual_exists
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
  | @copy _ x _ _ w p v =>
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

abbrev Chain (R : Table → Table → Prop) := Relation.ReflTransGen R
def Easy (R : Table → Table → Prop) (A B : Table) := R A B ∨ A.rho ≤ B.rho

variable {R : Table → Table → Prop}

theorem chain_le {w : Table → Ordinal.{0}} {o : Ordinal.{0}}
    (h : ∀ {A B}, R A B → w B < o → w A ≤ w B)
    (g : Chain R A B) (t : w B < o) : w A ≤ w B := by
  induction g with
  | refl => exact le_rfl
  | tail _ e ih =>
    have l := h e t
    exact le_trans (ih (lt_of_le_of_lt l t)) l

structure Preserved (R : Table → Table → Prop) : Prop where
  positive : ∀ {A B}, R A B → 0 < B.n
  front : ∀ {A B}, R A B → Chain (Easy R) A.front B.front
  keep : ∀ {A B}, R A B → Chain R A.keep B.keep

theorem Preserved.compare (p : Preserved R) (e : R A B) : A.rho ≤ B.rho := by
  induction B using (InvImage.wf Table.rho Ordinal.lt_wf).induction generalizing A with
  | h B ih =>
    have small : ∀ {X Y}, Easy R X Y → Y.rho < B.rho → X.rho ≤ Y.rho := by
      intro X Y s l
      rcases s with r|r
      · exact ih Y l r
      · exact r
    have aux : ∀ n, ∀ {X Y}, R X Y →
        (probe Y n).rho < B.rho → (probe X n).rho ≤ (probe Y n).rho := by
      intro n
      induction n with
      | zero =>
        intro X Y r t
        exact chain_le (w:=Table.rho) small (p.front r) t
      | succ n hn =>
        intro X Y r t
        exact chain_le (w:=fun W => (probe W n).rho) hn (p.keep r) t
    apply le_of_probes
    intro n
    have t := probe_lt (p.positive e) n
    exact lt_of_le_of_lt (aux n e t) t

theorem compare_chain (p : Preserved R) (c : Chain (Easy R) A B) : A.rho ≤ B.rho := by
  induction c with
  | refl => exact le_rfl
  | tail _ e ih => exact le_trans ih (e.elim p.compare id)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Preserved.compare
