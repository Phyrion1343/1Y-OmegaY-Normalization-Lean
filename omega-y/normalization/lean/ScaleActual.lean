import ScaleCode

/-!
Uniform native theorem. Positive expansion uses exactly the chosen
finite number of copies, with the final temporary column removed.
The zero and no-parent cases are handled directly.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open Expansion.Dynamics (Expr diagram diagram_build)
variable {s t : Expr} {i j m n x a k : Nat} {h : Addr} {front tail : List Nat} {last : Nat}
theorem zero_code (s : Expr) : code (Dynamics.next s 0) = (code s).take (len s - 1) := by
  rw [← code_take]
  exact congrArg code (Subtype.ext (Dynamics.next_zero s))

theorem blank_code (w : len s = x+1) (p : (code s).Blank x) (k : ℕ) :
    code (Dynamics.next s k) = (code s).take x := by
  obtain ⟨m,e⟩ := split_word w
  have last : m = 0 := by
    by_contra q
    have l : 1 < m+1 := by omega
    have t : (s.val.take x).length = x := by rw [List.length_take]; exact min_eq_left (by unfold len at w; omega)
    obtain ⟨v⟩ := prepare_word (show Legal (s.val.take x ++ [m+1]) by rw [← e]; exact s.property) l
    obtain ⟨h,b,_⟩ := Seam.exists_peak (p:=v) l
    rw [← prepare_code (p:=v) e,t] at b
    exact p b.bit
  subst m
  have c : s.val.getLast? = some 1 := by rw [e]; simp
  have v := Except.ok.inj ((Dynamics.next_run s k).symm.trans
    (expand_delete_of_trivial s.property k (.inr (.inl c))))
  change _ = s.val.take (len s-1) at v
  rw [w,Nat.add_sub_cancel] at v
  rw [← code_take]
  exact congrArg code (Subtype.ext v)

theorem physical_output {p : Preparation front last} (e : s.val = front ++ [last])
    (l : 1 < last) (k : ℕ) :
    code (Dynamics.next s k) =
      (fullBlock p l k).take (Table.border front.length p.root.column k) := by
  by_cases pos : 0 < k
  · have r := p.expandDiagram_of_blocks l pos (p.physicalBlock_run l k)
    have v : valuesOf (p.physicalBlock l k).pop = .ok (Dynamics.next s k).val := by
      have y := Dynamics.next_run s k
      unfold expand at y
      rw [e,r] at y
      exact y
    have b := expandDiagram_reconstruct (build_success_legal p.initial_build) r v
    have pre : Shared (p.physicalBlock l k) (p.physicalBlock l k).pop
        (Table.border front.length p.root.column k) := by
      intro i hi
      exact PreservesColumns.pop_prefix _ i (by
        rw [Array.size_pop,p.physicalBlock_size,Nat.add_sub_cancel]
        exact hi)
    rw [code_build b]
    symm
    apply Table.take_eq (shared_table (block_normal p l k) (build_normal_of_success b) pre)
    · exact (Nat.le_succ _).trans_eq (full_width p l k).symm
    change (p.physicalBlock l k).pop.size = _
    rw [Array.size_pop,p.physicalBlock_size,Nat.add_sub_cancel]
    rfl
  have eq : k = 0 := Nat.eq_zero_of_not_pos pos
  subst k
  have g : fullBlock p l 0 = ofBuild p.reduced_build :=
    read_eq _ _ _ _ (p.physicalBlock_zero l)
  have z : len s = front.length + 1 := by simp [len,e]
  rw [zero_code,z,Nat.add_sub_cancel,g,prepare_code (p:=p) e]
  simp only [Table.border,zero_mul,add_zero]
  apply Table.ext
  · simp only [Table.take_n]
    change min _ p.initial.size = min _ p.reduced.size
    simp [build_size p.initial_build,build_size p.reduced_build]
  intro h i j l'
  have y := l'.trans_le (min_le_left _ _)
  rw [Table.take_bit,Table.take_bit]
  exact and_congr_right fun _ => shared_table _ _ (Cut.share p) y

theorem actual (w : len s = x+1) (p : (code s).Peak x h a) (k : ℕ) :
    ∃ B : Table, B.n = Table.border x a k + 1 ∧ B.Ordered ∧
      p.down.Tiles B a x k ∧ code (Dynamics.next s k) = B.take (Table.border x a k) := by
  obtain ⟨m,e⟩ := split_word w
  generalize cu : s.val.take x = u at e
  have wl : u.length = x := by rw [← cu,List.length_take]; exact min_eq_left (by unfold len at w; omega)
  have l : 1 < m+1 := by
    by_contra! r
    have z : m = 0 := by omega
    subst m
    have b := at_one e
    rw [wl] at b
    exact b p.bit
  obtain ⟨v⟩ := prepare_word (show Legal (u ++ [m+1]) by rw [← e]; exact s.property) l
  clear cu w
  subst x
  generalize c : code s = A at p ⊢
  have eq := c.symm.trans (prepare_code (p:=v) e)
  clear c
  subst A
  obtain ⟨g,z,o⟩ := Seam.exists_peak (p:=v) l
  obtain ⟨rfl,rfl⟩ := p.unique z
  refine ⟨fullBlock v l k,full_width _ _ _,ordered_read _ _,?_,physical_output (p:=v) e l k⟩
  rw [← o]
  exact Motion.tiles _ _ _

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.actual
#print axioms OmegaY.Normalization.Scale.blank_code
#print axioms OmegaY.Normalization.Scale.zero_code
