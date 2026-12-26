import TallBound

/-!
A minimal counterexample above the dimension cut has to end in
a nontrivial digit. Its full loop runs all lie inside direct outputs.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
open Expansion.Dynamics (Expr diagram diagram_build diagram_normal KeyDimension seed)
open OneY.Normalization (Table code code_n)

theorem short_one : Short 1 := by
  intro i hi
  exact Row.coeff_ofList_above [1] i hi.le

theorem nonempty_high (x : Expr) (d : ¬ KeyDimension x 1) : x.val ≠ [] := by
  intro e
  apply d
  intro u
  have l : u.1.val < (diagram x).size := u.1.isLt
  simp [build_size (diagram_build x),e] at l

theorem last_high (x : Expr) (d : ¬ KeyDimension x 1) (l : KeyDimension (Dynamics.next x 0) 1)
    (e : x.val = front ++ [last]) : 1 < last := by
  have init := diagram_build x
  rw [e] at init
  have n := diagram_normal x
  have first := diagram_build (Dynamics.next x 0)
  rw [Dynamics.next_zero,e,List.length_append,List.length_singleton,Nat.add_sub_cancel,
    List.take_left] at first
  by_contra! low
  apply d
  intro u
  have b : u.1.val < front.length+1 := u.1.isLt.trans_eq (by
    change (diagram x).size = _
    simp [build_size init])
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with c|c
  · have v := bottom_num init n c
    have s : Short ((Frame.ofMountain (diagram x)).height (bottom n u.1)) := by
      rw [bottom_height]; exact short_one
    exact s.mono (column_le n rfl (fun r hr => False.elim
      ((n.upper_nontrivial _ _ (show Real (bottom n u.1) from Nat.zero_lt_one) hr).not_ge
        (v.trans_le low))))
  obtain ⟨v,g⟩ := (shared_symm (initial_shared first init)).twin c
  exact (show Short _ from l v).mono g.height.ge

theorem blocks_inside (p : Preparation front last) (pos : 1 < last) {x : Expr}
    (e : x.val = front ++ [last]) (n : Nat) :
    PreservesColumns (p.physicalBlock pos n) (diagram (Dynamics.next x (n+1))) := by
  have h := Dynamics.next_diagram_run x (n+1)
  rw [e] at h
  have a := p.expandDiagram_of_blocks pos (Nat.succ_pos n) (p.physicalBlock_run pos (n+1))
  rw [Except.ok.inj (h.symm.trans a)]
  exact p.physicalBlock_preserved_next_graph pos n

theorem sub_dimension {A C : Mountain} (g : PreservesColumns A C)
    (d : MountainKeyDimension C 1) : MountainKeyDimension A 1 := by
  intro u i h
  rw [← g.mapNode_height u]
  exact d _ i h

theorem unbounded_high (x : Expr) (d : ¬ KeyDimension x 1)
    (l : ∀ n, KeyDimension (Dynamics.next x n) 1) (s : ZeroY.Expr) :
    Bridge.ry s < rank x := by
  have ne := nonempty_high x d
  obtain ⟨front,last,e⟩ := (List.eq_nil_or_concat x.val).resolve_left ne
  rw [List.concat_eq_append] at e
  have pos := last_high x d (l 0) e
  obtain ⟨p⟩ := prepare_word (show Canonical.Legal (front ++ [last]) from e ▸ x.property) pos
  have low : ∀ n, MountainKeyDimension (p.physicalBlock pos n) 1 :=
    fun n => sub_dimension (blocks_inside p pos e n) (l (n+1))
  have rd := low 0
  rw [p.physicalBlock_zero] at rd
  have high : ¬ MountainKeyDimension p.initial 1 := by
    have b := diagram_build x
    rw [e] at b
    rw [Except.ok.inj (p.initial_build.symm.trans b)]
    exact d
  have u := high_last pos rd high
  obtain ⟨m,k⟩ := high_ranks s
  obtain ⟨v,r,_,b⟩ := u.unbounded pos low m
  have a := blocks_inside p pos e m
  refine (k _ (l (m+1)) _ (a.mapNode_real r) ?_).trans (step_lt ⟨ne,m+1,rfl⟩)
  rw [a.mapNode_height]
  exact b


theorem low_iff (x : Expr) :
    KeyDimension x 1 ↔ rank x < rank (seed 2) := by
  refine ⟨fun h => (Bridge.low_rank x h) ▸ Bridge.y_bound (Bridge.read x),?_⟩
  induction x using omegaY_step_wellFounded.induction with
  | h x ih =>
    intro l
    by_contra d
    have low (n : Nat) : KeyDimension (Dynamics.next x n) 1 :=
      ih _ ⟨nonempty_high x d,n,rfl⟩ ((step_lt ⟨nonempty_high x d,n,rfl⟩).trans l)
    obtain ⟨s,e⟩ := (Bridge.exact_interval x).mpr l
    exact (unbounded_high x d low s).ne e

theorem cut_iff (x : Expr) :
    KeyDimension x 1 ↔ Dynamics.Lex (normal x) (seed 2) := by
  rw [low_iff,← Bridge.exact_interval,Bridge.normalized_cut]

theorem rank_iff (x : Expr) :
    KeyDimension x 1 ↔ ∃ s : ZeroY.Expr, Bridge.ry s = rank x :=
  (low_iff x).trans (Bridge.exact_interval x).symm

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.low_iff
#print axioms OmegaY.Normalization.Low.cut_iff
#print axioms OmegaY.Normalization.Low.rank_iff
