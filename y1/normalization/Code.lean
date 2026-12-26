import BandActual
import Diagonal
import Peak

/-! # Coding the full numeric 1-Y tower by a finite table -/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def code (s : Expr) : Table where
  n := length s
  bit := fun k q i j => j < length s ∧ Arc (graph s k) q i j
  width := fun e => e.1
  fits := by
    intro j
    refine ⟨fun e => ⟨e.2.le,e.2.lt⟩,?_,?_,?_,?_,?_,sequenceBound s.values-1,?_⟩
    · exact fun e l => ⟨Nat.lt_trans e.2.lt e.1,e.2.to_src l⟩
    · intro k q g a b l
      have l' := (b.2.from_root a.2 (Nat.le_of_lt l)).to_src l
      exact ⟨Nat.lt_trans b.2.lt b.1,l'⟩
    · exact fun a l => ⟨fun e => ⟨Nat.lt_trans a.2.lt a.1,e.2.cancel a.2 l⟩,
        fun e => ⟨a.1,e.2.trans a.2⟩⟩
    · exact fun e b => ⟨e.1,e.2.lower b.2⟩
    · exact fun e l => ⟨e.1,e.2.next_layer l⟩
    · intro k q i e
      obtain ⟨p,hp⟩ := (graph s k).parent_exists _ _ (height_from_ancestor e.2.row.1)
      exact layer_bound s e.1 hp

@[simp] theorem code_n (s : Expr) : (code s).n = length s := rfl

variable {s t : Expr} {k q i j r p : Nat} {z : RootAddress}

theorem code_iff (l : j < length s) : code s k q i j ↔ Arc (graph s k) q i j :=
  and_iff_right l

theorem code_take (s : Expr) (n : Nat) : code (s.take n) = (code s).take n := by
  have w : length (s.take n) = min n (length s) := List.length_take
  refine Table.ext w ?_
  intro k q i j l
  rw [code_n,w] at l
  have a := Nat.lt_min.mp l
  rw [Table.take_bit, and_iff_right a.1,code_iff a.2,
      code_iff (show j < length (s.take n) by rwa [w])]
  exact (agree_take s n).arc_iff a.1

abbrev Bad.key (_h : Bad s z) := (graph s z.layer).rootAt z.row (length s-1)

theorem Bad.peak (h : Bad s z) :
    Table.Peak (code s) (length s-1) z.layer (Bad.key h) z.column := by
  have w := h.nonempty
  refine ⟨(code_iff (by omega)).mpr ⟨z.row,.direct (Bad.edge h).1,rfl⟩,?_⟩
  intro k q i a
  obtain ⟨r,b,eq⟩ := (code_iff (show length s-1 < length s by omega)).mp a
  obtain ⟨l,t⟩ := BadAt.bound_path (Bad.edge h) b
  have high : z.row < (graph s z.layer).height (length s-1) :=
    (graph s z.layer).parent_source (r:=z.row) (c:=length s-1) (p:=z.column) (Bad.edge h).1
  refine ⟨l,?_,?_⟩
  · intro e; subst k
    rcases Nat.eq_or_lt_of_le (t rfl) with e|lt
    · subst r; exact Nat.le_of_eq eq.symm
    · rw [← eq]
      exact Nat.le_of_lt ((graph s z.layer).rootAt_strict_mono lt (Nat.le_of_lt high))
  · intro e g; subst k
    rcases Nat.eq_or_lt_of_le (t rfl) with e|lt
    · subst r
      rcases before_parent b (Bad.edge h).1 with p|p
      · exact Nat.le_of_eq p
      · exact Nat.le_of_lt p.lt
    · have ne := (graph s z.layer).rootAt_strict_mono lt (Nat.le_of_lt high)
      exact False.elim (Nat.ne_of_lt ne (eq.trans g))

theorem blank_of_none (h : findBadRoot s.values s.legal (length s-1) = none) :
    Table.Blank (code s) (length s-1) := by
  intro k q i e
  obtain ⟨l,r,hp,_⟩ := e
  obtain ⟨z,g⟩ := positive_right (s:=s) hp
  unfold Bad at g
  rw [h] at g
  contradiction

theorem Bad.down_iff (h : Bad s z) {j} (e : j ≤ length s-1) :
    (Bad.peak h).down k q i j ↔ Arc (Bad.copies h k) q i j := by
  have end' := h.left
  rcases Nat.eq_or_lt_of_le e with eq|lt
  · subst j
    rcases Nat.lt_or_ge i z.column with l|l
    · rw [(Bad.peak h).left_iff l,code_iff (by omega)]
      exact (seam_left (k:=k) (Bad.edge h) l).symm
    · rw [(Bad.peak h).right_iff l,code_iff (by omega)]
      exact (seam_right (k:=k) (Bad.edge h) l).symm
  · rw [(Bad.peak h).down_same lt,code_iff (by omega)]
    exact (Agrees.arc_iff h.agree_start lt).symm

theorem Bad.output_iff (h : Bad s z) {n} (e : j < length (expand s n)) :
    code (expand s n) k q i j ↔ Arc (Bad.copies h k) q i j :=
  (code_iff e).trans ((h.agree n).arc_iff e)

end OneY.Normalization
