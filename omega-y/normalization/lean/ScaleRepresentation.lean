import ScaleBetween

/-!
An exact order-preserving correspondence between native legal
words and ordered finite tables. The inverse is forced by repeated
seams, without a bound on the largest entry.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open Expansion.Dynamics (Expr diagram diagram_build)
variable {s t : Expr} {i j m n x a k : Nat} {h : Addr} {front tail : List Nat} {last : Nat}
theorem snoc_inc (r : 0 < len s) (m : ℕ) :
    Earlier (col (code (snoc s r m)) (len s)) (col (code (snoc s r (m+1))) (len s))
      (len s) := by
  obtain ⟨h,a,p,e⟩ := snoc_down r m
  rw [← e]
  exact p.lt_down

theorem snoc_strict (r : 0 < len s) (l : m < n) :
    Earlier (col (code (snoc s r m)) (len s)) (col (code (snoc s r n)) (len s))
      (len s) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|v
    · exact snoc_inc r _
    exact (ih v).trans (snoc_inc r n)

theorem snoc_injective (r : 0 < len s) (e : code (snoc s r m) = code (snoc s r n)) :
    m = n := by
  rcases lt_trichotomy m n with l|l|l
  · exact ((snoc_strict r l).2 (by rw [e]; exact .refl _ _)).elim
  · exact l
  exact ((snoc_strict r l).2 (by rw [e]; exact .refl _ _)).elim

theorem single_word (l : len s = 1) : s.val = [1] := by
  rcases s.property with h|⟨v,h,_⟩
  · simp [len,h] at l
  simp [len,h] at l
  simpa [l] using h

theorem code_injective : Function.Injective code := by
  suffices ∀ x : ℕ, ∀ s t : Expr, len s = x → code s = code t → s = t from
    fun s t h => this _ s t rfl h
  intro x
  induction x with
  | zero =>
    intro s t e b
    have y := (code_n t).symm.trans ((congrArg Table.n b.symm).trans ((code_n s).trans e))
    exact Subtype.ext ((List.length_eq_zero_iff.mp e).trans (List.length_eq_zero_iff.mp y).symm)
  | succ x ih =>
    intro s t e b
    have y := (code_n t).symm.trans ((congrArg Table.n b.symm).trans ((code_n s).trans e))
    by_cases z : 0 < x
    · have l : len (Dynamics.take s x) = x := by
        change (s.val.take x).length = _
        rw [List.length_take]
        exact min_eq_left (Nat.le_of_lt e.ge)
      have d := ih (Dynamics.take s x) (Dynamics.take t x) l (by rw [code_take,b,code_take])
      obtain ⟨m,r,v⟩ := snoc_split e z
      obtain ⟨n,f,g⟩ := snoc_split y z
      have q : t = snoc (Dynamics.take s x) r n := g.trans (Subtype.ext (congrArg (fun u : Expr => u.val ++ [n+1]) d.symm))
      have k := snoc_injective r (((congrArg code v).symm.trans b).trans (congrArg code q))
      exact v.trans (by rw [k]; exact q.symm)
    obtain rfl : x = 0 := by omega
    exact Subtype.ext ((single_word e).trans (single_word y).symm)

theorem small_table {A B : Table} (w : A.n = B.n) (l : A.n ≤ 1) : A = B := by
  apply Table.ext w
  intro h i j y
  constructor <;> intro v <;> have := Table.lt v <;> omega

theorem repr_last (r : 0 < len s) (A : Table) (w : A.n = len s+1)
    (t : A.Same (code s) (len s)) (o : A.Ordered) :
    ∃ m, A = code (snoc s r m) := by
  revert w t o
  apply A.last_induction (len s)
  · intro B z y u _
    refine ⟨0, Table.column_ext (u.trans (snoc_pre r 0).symm) y (by simp) ?_⟩
    exact iff_of_false (fun e => z e) (fun e => snoc_blank r e)
  intro B g a p ih v b u
  obtain ⟨m,q⟩ := ih p.down_n (p.down_same.trans b) (u.down p)
  obtain ⟨h,i,f,l⟩ := snoc_down r m
  exact ⟨m+1,p.no_merge f v (by simp) u (code_order _) (q.trans l.symm)⟩

theorem Table.Ordered.represent {A : Table} (o : A.Ordered) : ∃ s, A = code s := by
  generalize e : A.n = n
  induction n generalizing A with
  | zero =>
    let z : Expr := ⟨[],Or.inl rfl⟩
    exact ⟨z,small_table (e.trans (code_n z).symm) (by omega)⟩
  | succ n ih =>
    by_cases r : 0 < n
    · obtain ⟨s,t⟩ := ih (o.take n) (by simp [e])
      have l : len s = n := by rw [← code_n,← t,Table.take_n,e,min_eq_left (Nat.le_succ n)]
      obtain ⟨m,eq⟩ := repr_last (s:=s) (by omega) A (by omega)
        (by rw [l,← t]; exact (Table.take_same A n).symm) o
      exact ⟨_,eq⟩
    let z : Expr := ⟨[1],.inr ⟨[],rfl,by simp⟩⟩
    exact ⟨z,small_table ((show A.n = 1 by omega).trans (code_n z).symm) (by omega)⟩

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.code_injective
#print axioms OmegaY.Normalization.Scale.Table.Ordered.represent
