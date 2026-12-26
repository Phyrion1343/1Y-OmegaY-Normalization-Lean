import Adjacent
import NativeBridge
import NoBetween

/-! # Numerical successors over a fixed nonempty prefix -/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s t : Expr} {m n j k : Nat}

/-- Append the positive entry n+1 to a nonempty expression. -/
def snoc (s : Expr) (w : 0 < length s) (n : Nat) : Expr :=
  ⟨s.values ++ [n+1],by
    refine ⟨?_,.inr ?_⟩
    · intro v h
      rcases List.mem_append.mp h with a|a
      · exact s.legal.1 _ a
      · simp only [List.mem_singleton] at a
        omega
    have a := s.legal.2.resolve_left (List.length_pos_iff.mp w)
    cases z : s.values with
    | nil => simp [z] at a
    | cons u l => rw [z] at a; exact a⟩

variable {w : 0 < length s}

@[simp] theorem snoc_len (w : 0 < length s) (n : Nat) : length (snoc s w n) = length s+1 :=
  by simp [length,snoc]

theorem snoc_take (w : 0 < length s) (n : Nat) : (snoc s w n).take (length s) = s := by
  apply Expr.ext
  change (s.values ++ [n+1]).take s.values.length = s.values
  simp

theorem snoc_pre (w : 0 < length s) (n : Nat) :
    Table.Same (code (snoc s w n)) (code s) (length s) := by
  have e := code_take (snoc s w n) (length s)
  rw [snoc_take] at e
  exact (e.symm ▸ Table.take_same _ _).symm

theorem snoc_same (w : 0 < length s) (n m : Nat) :
    Table.Same (code (snoc s w n)) (code (snoc s w m)) (length s) :=
  (snoc_pre w n).trans (snoc_pre w m).symm

theorem snoc_split (h : length t = j+1) (l : 0 < j) :
    ∃ n, ∃ v : 0 < length (t.take j), t = snoc (t.take j) v n := by
  have g : j < t.values.length := by unfold length at h;omega
  have v : 0 < length (t.take j) := by
    change 0 < (t.values.take j).length
    rw [List.length_take];omega
  have p := t.legal.1 _ (List.getElem_mem g)
  refine ⟨t.values[j]-1,v,Expr.ext ?_⟩
  change t.values = t.values.take j ++ [t.values[j]-1+1]
  rw [Nat.sub_add_cancel p,← List.take_succ_eq_append_getElem g,List.take_of_length_le (Nat.le_of_eq h)]

theorem snoc_link (w : 0 < length s) (l : length s = j+1) (k m : Nat) :
    ∃ n, m < n ∧ code (snoc s w n) k j j (j+1) := by
  let B := sequenceBound s.values
  let n := m+1+(B+(k+1)*(B*B))
  refine ⟨n,by unfold n;omega,adjacent_high (B:=B) (by rw [snoc_len,l];omega) ?_ ?_⟩
  · change (s.values ++ [n+1])[j]?.getD 1 ≤ B
    rw [List.getElem?_append_left (show j < s.values.length by change j < length s;omega)]
    exact sequence_value_le_bound s.values j
  · change B+(k+1)*(B*B) < (s.values ++ [n+1])[j+1]?.getD 1
    rw [← l]
    unfold length
    simp
    unfold n;omega

theorem snoc_bad (w : 0 < length s) (n : Nat) :
    ∃ z, Bad (snoc s w (n+1)) z := by
  let t := snoc s w (n+1)
  apply Option.ne_none_iff_exists'.mp
  intro hn
  have e := ofSequence_rootsOne t.values t.legal _ ((findBadRoot_none_iff _ _ _).mp hn)
  change t.values[length t-1]?.getD 1 = 1 at e
  have l : length t = length s+1 := snoc_len _ _
  rw [l,Nat.add_sub_cancel] at e
  simp [length,t,snoc] at e

theorem snoc_down (w : 0 < length s) (n : Nat) :
    ∃ K r y, ∃ p : Table.Peak (code (snoc s w (n+1))) (length s) K r y,
      p.down = code (snoc s w n) := by
  let t := snoc s w (n+1)
  have len : length t-1 = length s := by rw [show t = _ from rfl,snoc_len];omega
  obtain ⟨z,hz⟩ := snoc_bad w n
  change Bad t z at hz
  have hy := hz.left
  have wid : length s < length (expand t 1) := by
    rw [Bad.size hz,Table.border,Nat.one_mul];omega
  have last := expandValues_first_seam_succ t.values t.legal 1 hz (by decide)
  rw [show t.values.length-1 = length s from len] at last
  have val : (expand t 1).values[length s] = n+1 := by
    change (expand t 1).values[length s]?.getD 1 + 1 = t.values[length s]?.getD 1 at last
    rw [List.getElem?_eq_getElem wid] at last
    simpa [t,snoc,length] using last
  have eq : (expand t 1).take (length s+1) = snoc s w n := by
    apply Expr.ext
    change (expand t 1).values.take (length s+1) = s.values ++ [n+1]
    rw [List.take_succ_eq_append_getElem wid,val]
    have h : (expand t 1).values.take (length t-1) = t.values.take (length t-1) :=
      expandValues_take t.values t.legal 1
    rw [len] at h
    rw [h];simp [t,snoc,length]
  have d : (Bad.peak hz).down = code (snoc s w n) := by
    rw [← eq,code_take]
    exact (Table.take_eq (by rw [← len];exact (Bad.tiles hz 0).start) wid
      (by rw [Table.Peak.down_n,len])).symm
  refine ⟨z.layer,Bad.key hz,z.column,?_⟩
  have a : ∃ p : Table.Peak (code t) (length t-1) z.layer (Bad.key hz) z.column,
      p.down = code (snoc s w n) := ⟨_,d⟩
  rwa [len] at a

theorem snoc_short (w : 0 < length s) (z : n < m) :
    Table.Short (code (snoc s w n)) (length s) (code (snoc s w m)) (length s) (length s) := by
  induction z with
  | refl =>
    obtain ⟨_,_,_,p,h⟩ := snoc_down w n
    rw [← h];exact p.short
  | @step b _ ih =>
    obtain ⟨_,_,_,p,h⟩ := snoc_down w b
    have e := p.short
    rw [h] at e
    exact ih.trans e (snoc_same w _ _)

theorem snoc_blank (w : 0 < length s) :
    Table.Blank (code (snoc s w 0)) (length s) := by
  let t := snoc s w 0
  have l : length t-1 = length s := by unfold t;rw [snoc_len];omega
  have g : findBadRoot t.values t.legal (length t-1) = none := by
    apply (findBadRoot_none_iff _ _ _).mpr
    cases h : (ofSequence t.values).forest.parent (length t-1) with
    | none => rfl
    | some i =>
      obtain ⟨p,u⟩ := (ofSequence t.values).parent_values h
      have e : (ofSequence t.values).value (length t-1) = 1 := by
        rw [l]
        change (s.values ++ [1])[s.values.length]?.getD 1 = 1
        simp
      omega
  have a := blank_of_none (s:=t) g
  rwa [l] at a

end OneY.Normalization
