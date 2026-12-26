import Control
import Rank

/-! # Monotonicity of the native rank for all diagram embeddings -/
namespace OneY.Normalization
open RootGeometry Numeric RootIndexed
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem take_strict (t : Expr) {m : Nat} (h : m < length t) :
    StrictDescent (t.take m) t := by
  rcases (path_take t m).eq_or_strictDescent with e | d
  · have l := length_take t m (Nat.le_of_lt h)
    rw [e] at l
    omega
  · exact d

/-- The right side may spend several steps to realign its last column.
The number of copies in the left step is unrestricted. -/
theorem simulate {s t : Expr} (p : Embeds s t) (u : Expr) (child : Step u s) :
    ∃ v, StrictDescent v t ∧ Embeds u v := by
  induction t using wf.transGen.induction with
  | h t ih =>
    obtain ⟨f,F⟩ := p
    have pos : 0 < length s := List.length_pos_iff.mpr (step_iff_nonempty.mp child).1
    have hx : length s-1 < length s := by omega
    have hy := F.bound hx
    have ne : t.values ≠ [] := List.length_pos_iff.mp (show 0 < length t by omega)
    by_cases last : f (length s-1) = length t-1
    · cases hb : findBadRoot s.values s.legal (length s-1) with
      | none =>
        obtain ⟨_,n,en⟩ := step_iff_nonempty.mp child
        have eq : u = s.take (length s-1) := by
          rw [← en]
          exact Expr.ext (expandValues_of_no_parent _ s.legal n
            ((findBadRoot_none_iff _ _ _).mp hb))
        rw [eq]
        refine ⟨t.take (length t-1),take_strict t (by omega),f,?_⟩
        rw [length_take _ _ (Nat.sub_le _ _),length_take _ _ (Nat.sub_le _ _)]
        refine F.restrict (agree_take _ _) (agree_take _ _) (Nat.sub_le _ _) ?_
        intro i hi
        rw [← last]
        exact F.inc hi hx
      | some z =>
        obtain ⟨z',hp,choice⟩ := terminal_choice (s:=s) (z:=z) hb F last
        rcases choice with a | lower
        · obtain ⟨_,n,en⟩ := step_iff_nonempty.mp child
          rw [← en]
          exact ⟨expand t n,.single (step_iff_nonempty.mpr ⟨ne,n,rfl⟩),
            aligned_expands (s:=s) (t:=t) (bad:=hb) (bad':=hp) a n⟩
        · have st : Step (expand t 1) t := step_iff_nonempty.mpr ⟨ne,1,rfl⟩
          obtain ⟨v,desc,hv⟩ := ih _ (.single st) lower
          exact ⟨v,.tail desc st,hv⟩
    · let m := f (length s-1)+1
      have mt : m < length t := by unfold m; omega
      have cut : Embeds s (t.take m) := by
        refine ⟨f,?_⟩
        rw [length_take _ _ (Nat.le_of_lt mt)]
        apply F.restrict (fun _ _ _ _ => rfl) (agree_take _ _) (Nat.le_refl _)
        intro i hi
        exact Nat.lt_succ_of_le (F.le (by omega : i ≤ length s-1) hx)
      have d := take_strict _ mt
      obtain ⟨v,sd,ev⟩ := ih _ d cut
      exact ⟨v,Relation.TransGen.trans sd d,ev⟩

theorem rank_le_of_embeds {s t : Expr} (h : Embeds s t) : rank s ≤ rank t :=
  cover (@simulate) h

end OneY.Normalization

#print axioms OneY.Normalization.simulate
#print axioms OneY.Normalization.rank_le_of_embeds
