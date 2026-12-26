import LowRestore

/-!
# The physical board of a low word is the numeric 1-Y table of that same word

This proof is independent of any identification of ordinal types. It
uses a physical cut, the exact decrement, and uniqueness of a numerical
successor in the ordered table space.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical
variable {A B : Mountain} {a b : Row} {k q i j t m : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {front w : List Nat} {last : Nat}
open OneY.Normalization (Table)

open Expansion OneY.Normalization

theorem short_pre (s : Shared A B m) (v : A.size = m) (h : Supported (G) 1) :
    Supported (F) 1 := by
  intro u d hd
  have a : u.1.val < m := u.1.isLt.trans_eq v
  obtain ⟨w,t⟩ := s.twin a
  rw [← t.height]
  exact h _ _ hd

theorem code_end {s : ZeroY.Expr} (r : 0 < OneY.Normalization.length s)
    (v : build s.values = .ok B)
    (pre : board (build_normal_of_success v) = code s)
    (g : build (s.values ++ [m+1]) = .ok A) (sup : Supported (F) 1) :
    board (build_normal_of_success g) = code (snoc s r m) := by
  induction m generalizing A with
  | zero =>
    apply end_one r g
    rw [← pre]
    exact shared_board _ _ (shared_symm (initial_shared v g))
  | succ m ih =>
    have high : 1 < m+1+1 := by omega
    obtain ⟨p⟩ := prepare_word (build_success_legal g) high
    have eq := Except.ok.inj (g.symm.trans p.initial_build)
    subst A
    obtain ⟨a⟩ := p.root_geometry high
    have z : Short p.lastTop.row := by
      rw [← Cut.height a]
      exact sup _
    obtain ⟨q,b⟩ := Cut.peak a z
    refine restore (ordered g) r ?_ b ?_
    · change p.initial.size = s.values.length + 1
      simp [build_size g]
    rw [← Cut.seam high a z b]
    exact ih p.reduced_build (p.reduced_key_dimension high sup)

theorem numerical {s : ZeroY.Expr} (h : build s.values = .ok A) (g : Supported (F) 1) :
    board (build_normal_of_success h) = code s := by
  generalize e : OneY.Normalization.length s = d
  induction d generalizing s A with
  | zero =>
    apply thin_table
    · exact build_size h
    change A.size ≤ 1
    rw [build_size h]
    exact le_trans e.le (by decide)
  | succ d ih =>
    by_cases hd : 0 < d
    · obtain ⟨m,r,v⟩ := snoc_split e hd
      generalize ew : s.take d = w at r v
      have le : OneY.Normalization.length w = d := by
        rw [← ew]
        change (s.values.take d).length = d
        rw [List.length_take]
        exact min_eq_left (Nat.le_of_lt e.ge)
      subst s
      change build (w.values ++ [m+1]) = .ok A at h
      obtain ⟨B,l⟩ := (build_succeeds_iff_legal _).mpr (build_success_legal h).front
      exact code_end r l (ih l (short_pre (initial_shared l h) (build_size l) g) le) h g
    apply thin_table
    · exact build_size h
    change A.size ≤ 1
    rw [build_size h]
    exact le_trans e.le (by omega)

open Expansion.Dynamics (Expr diagram diagram_build diagram_normal KeyDimension)
theorem physical_code (s : Expr) (k : KeyDimension s 1) :
    board (diagram_normal s) = code (Bridge.read s) :=
  numerical (s:=Bridge.read s) (diagram_build s) k

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.physical_code
#print axioms OmegaY.Normalization.Low.ordered
#print axioms OmegaY.Normalization.Low.Cut.seam
