import Blocks

/-!
# A finite test for equality of two expansion tails, II

For arbitrary 1-Y words, a fixed translation of the copy count can be
verified exactly at counts 1 and 2. This uses the canonical rebuilding
theorems for actual finite outputs, including the inherited forests.
-/
namespace OneY.Normalization

open OneY.Numeric OneY.RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 800000

def tower (s : Expr) (k : Nat) : RowMountain :=
  mountain (layers (rootedSequence s.values s.legal) k).row
    (layers (rootedSequence s.values s.legal) k).positive

private theorem tower_value (s : Expr) {K : Nat} (hK : sequenceBound s.values ≤ K) :
    TowerReconstruction.assemble ((List.range' 0 K).map (tower s)) (fun _ => 1) =
      (ofSequence s.values).value := by
  have h := TowerReconstruction.assemble_originalGraphs
    (rootedSequence s.values s.legal) 0 K
  have eq : (layers (rootedSequence s.values s.legal) (0+K)).row.value = (fun _ => 1) := by
    funext c
    exact sequence_layers_all_one _ _ (by omega) c
  rw [eq] at h
  exact h

theorem tower_injective {s t : Expr} (len : s.values.length = t.values.length)
    (eq : ∀ k c, c < s.values.length → SameColumn (tower s k) (tower t k) c) : s = t := by
  apply Expr.ext
  apply List.ext_getElem len
  intro i hi hj
  let K := max (sequenceBound s.values) (sequenceBound t.values)
  have e := TowerReconstruction.assemble_family_prefix (tower s) (tower t)
    (fun _ => 1) (fun _ => 1) s.values.length
    (fun k c hc => (eq k c hc).1) (fun k r c hc => (eq k c hc).2 r)
    (fun _ _ => rfl) 0 K i hi
  rw [tower_value s (le_max_left _ _), tower_value t (le_max_right _ _)] at e
  change s.values[i]?.getD 1 = t.values[i]?.getD 1 at e
  simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using e

private def root (s : Expr) := findBadRoot s.values s.legal (s.values.length-1)
private def width (s : Expr) := s.values.length-1

private theorem constant {s : Expr} (h : root s = none) (i j : Nat) :
    expand s i = expand s j := by
  have e := (findBadRoot_none_iff s.values s.legal (width s)).mp h
  apply Expr.ext
  change expandValues _ _ _ = expandValues _ _ _
  rw [expandValues_of_no_parent _ _ _ e, expandValues_of_no_parent _ _ _ e]

variable {s t : Expr} {z w : RootAddress}

private theorem root_lt (h : root s = some z) : z.column < width s := by
  have bad := (findBadRoot_sound s.values s.legal (width s) h).2
  exact (rows (layers (rootedSequence s.values s.legal) z.layer).row z.row).forest.parent_left bad.1

private theorem length (h : root s = some z) (n : Nat) :
    (expand s n).values.length = width s + n*(width s-z.column) := by
  change (expandValues s.values s.legal n).length = _
  rw [expandValues_of_badRoot _ _ _ h, reconstructedValues_length]
  rfl

private theorem successive_ne (h : root s = some z) (n : Nat) :
    expand s (1+n) ≠ expand s (2+n) := by
  intro e
  have l := congrArg (fun a : Expr => a.values.length) e
  change (expand s (1+n)).values.length = (expand s (2+n)).values.length at l
  rw [length h, length h, Nat.add_mul, Nat.add_mul, Nat.one_mul] at l
  have := root_lt h
  omega

private def graph (h : root s = some z) (k : Nat) : RowMountain :=
  expandedMountain _ (findBadRoot_sound s.values s.legal (width s) h).2 k

private theorem graph_matches (h : root s = some z) (n k c : Nat)
    (hc : c < (expand s n).values.length) :
    SameColumn (tower (expand s n) k) (graph h k) c :=
  ⟨expandValues_height_of_badRoot _ _ n h k hc,
   fun r => expandValues_parent_of_badRoot _ _ n h k r hc⟩

private theorem matching_graphs (h : root s = some z) (g : root t = some w)
    {m n : Nat} (e : expand s m = expand t n) (k c : Nat)
    (hc : c < (expand s m).values.length) : SameColumn (graph h k) (graph g k) c := by
  have a := graph_matches h m k c hc
  rw [e] at a hc
  have b := graph_matches g n k c hc
  exact ⟨a.1.symm.trans b.1,fun r => (a.2 r).symm.trans (b.2 r)⟩

private theorem all_copies (h : root s = some z) (g : root t = some w)
    (a : Nat) (e1 : expand s 1 = expand t (1+a)) (e2 : expand s 2 = expand t (2+a))
    (n : Nat) : expand s n = expand t (n+a) := by
  have h1 : (expand s 1).values.length = (expand t (1+a)).values.length := by rw [e1]
  have h2 : (expand s 2).values.length = (expand t (2+a)).values.length := by rw [e2]
  rw [length h, length g, Nat.add_mul, Nat.one_mul, Nat.one_mul] at h1
  rw [length h, length g, Nat.add_mul] at h2
  have lh := root_lt h
  have lg := root_lt g
  have L : width t-w.column = width s-z.column := by omega
  have Y : w.column+a*(width t-w.column) = z.column := by omega
  have eq : ∀ k c, SameColumn (graph h k) (graph g k) c := by
    intro k c
    have A : Period (graph h k) z.column (width s-z.column) :=
      expanded_period _ (findBadRoot_sound s.values s.legal _ h).2 k
    have B : Period (graph g k) w.column (width t-w.column) :=
      expanded_period _ (findBadRoot_sound t.values t.legal _ g).2 k
    have B' := B.shift a
    rw [Y,L] at B'
    apply A.extends_eq B' (by omega) _ c
    intro j hj
    apply matching_graphs h g e2 k j
    rw [length h]
    omega
  have len : (expand s n).values.length = (expand t (n+a)).values.length := by
    rw [length h,length g,Nat.add_mul,L]
    rw [L] at Y
    omega
  apply tower_injective len
  intro k c hc
  have p := graph_matches h n k c hc
  have q := graph_matches g (n+a) k c (by rwa [← len])
  exact ⟨p.1.trans ((eq k c).1.trans q.1.symm),
    fun r => (p.2 r).trans (((eq k c).2 r).trans (q.2 r).symm)⟩

/-- Two positive copy counts suffice, even when the layer, root, and
period have not been supplied. The statement includes count zero. -/
theorem tail_iff (s t : Expr) (a : Nat) :
    (∀ n, expand s n = expand t (n+a)) ↔
      expand s 1 = expand t (1+a) ∧ expand s 2 = expand t (2+a) := by
  refine ⟨fun h => ⟨h 1,h 2⟩, ?_⟩
  rintro ⟨e1,e2⟩ n
  cases h : root s with
  | none =>
    cases g : root t with
    | none => exact (constant h n 1).trans (e1.trans (constant g _ _))
    | some w => exact False.elim (successive_ne g a (e1.symm.trans ((constant h 1 2).trans e2)))
  | some z =>
    cases g : root t with
    | none => exact False.elim (successive_ne h 0 (e1.trans ((constant g _ _).trans e2.symm)))
    | some w => exact all_copies h g a e1 e2 n

theorem rank_of_two (hs : s.values ≠ []) (ht : t.values ≠ []) (a : Nat)
    (e1 : expand s 1 = expand t (1+a)) (e2 : expand s 2 = expand t (2+a)) :
    rank s = rank t :=
  shifted_expansions hs ht a ((tail_iff s t a).mpr ⟨e1,e2⟩)

theorem normalize_of_two (hs : s.values ≠ []) (ht : t.values ≠ []) (a : Nat)
    (e1 : expand s 1 = expand t (1+a)) (e2 : expand s 2 = expand t (2+a))
    (gen : Generated t) : IsNormalForm s t :=
  ⟨gen,(rank_of_two hs ht a e1 e2).symm⟩

end OneY.Normalization

#print axioms OneY.Normalization.tail_iff
#print axioms OneY.Normalization.normalize_of_two
