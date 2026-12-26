import ZeroY.Dynamics.Prefix
import OneY.RootIndexed.SpliceGeometry
import OneY.ExpansionCanonical
import OneY.ExpansionOrder

/-!
# Ancestors in the original extracted mountains

A lower bound on the root of a row is sufficient for a single edge.
For the transfer of a whole original graph these bounds imply exact
matching of the row roots, including at lifted reference rows.
-/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false

abbrev Tower := Nat → RowMountain
abbrev base (s : Expr) := rootedSequence s.values s.legal
abbrev graph (s : Expr) : Tower := originalMountain (base s)
abbrev length (s : Expr) := s.values.length

def Link (M : RowMountain) (q i j : Nat) : Prop :=
  ∃ r, (M.row r).Ancestor i j ∧ q ≤ M.rootAt r j

namespace Link
variable {M : RowMountain} {q u i j t : Nat}

theorem mono (h : Link M q i j) (le : u ≤ q) : Link M u i j := by
  obtain ⟨r,a,b⟩ := h
  exact ⟨r,a,Nat.le_trans le b⟩

theorem lt (h : Link M q i j) : i < j := by
  obtain ⟨r,a,_⟩ := h
  exact a.lt

theorem trans (h : Link M q i j) (g : Link M q j t) : Link M q i t := by
  obtain ⟨r,a,b⟩ := h
  obtain ⟨s,c,d⟩ := g
  rcases Nat.le_total r s with e | e
  · have a' := ParentForest.Refines.ancestor (M.refines_le e) c
    refine ⟨r, a.trans a', ?_⟩
    exact Nat.le_trans b (Nat.le_of_eq (ParentForest.root_eq_of_ancestor a').symm)
  · exact ⟨s, (ParentForest.Refines.ancestor (M.refines_le e) a).trans c, d⟩

theorem root_path (h : Link M q q j) :
    M.rootAt (M.height q) j = q ∧ (M.row (M.height q)).Ancestor q j := by
  obtain ⟨r,hp,he⟩ := h
  have fa : M.rootAt r j = M.rootAt r q := ParentForest.root_eq_of_ancestor hp
  have ea : M.rootAt r q = q := Nat.le_antisymm (M.rootAt_le _ _) (fa ▸ he)
  have hn := M.parent_rootAt r q
  rw [ea] at hn
  have le := (M.parent_none_iff r q).mp hn
  have a := ParentForest.Refines.ancestor (M.refines_le le) hp
  exact ⟨(show M.rootAt _ j = M.rootAt _ q from
    ParentForest.root_eq_of_ancestor a).trans (M.top_root _),a⟩

theorem exact_row (h : Link M q i j) (hr : Link M q q j) :
    ∃ r, (M.row r).Ancestor i j ∧ M.rootAt r j = q := by
  obtain ⟨r,ha,he⟩ := h
  obtain ⟨eq,hp⟩ := hr.root_path
  have ht : M.height q ≤ r := by
    apply Nat.le_of_not_lt
    intro lt
    have low : r < M.height (M.rootAt (M.height q) j) := by rw [eq]; exact lt
    have l := M.rootAt_lt low
    rw [M.rootAt_rootAt (Nat.le_of_lt lt),eq] at l
    omega
  exact ⟨_,ParentForest.Refines.ancestor (M.refines_le ht) ha,eq⟩

end Link

def Maps (A B : Tower) (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ {k r c p}, c < n → ((A k).row r).parent c = some p →
    Link (B k) (f ((A k).rootAt r c)) (f p) (f c)

namespace Maps
variable {A B : Tower} {f : Nat → Nat} {n k r c p : Nat}

theorem chain (h : Maps A B f n) (hc : c < n) (a : ((A k).row r).Ancestor p c) :
    Link (B k) (f ((A k).rootAt r c)) (f p) (f c) := by
  induction a with
  | direct e => exact h hc e
  | @step i j _ e ih =>
    have hi := ((A k).row r).parent_left e
    have b := ih (by omega)
    rw [← (A k).rootAt_of_parent e] at b
    exact b.trans (h hc e)

theorem exact_ancestor (h : Maps A B f n) (hc : c < n)
    (a : ((A k).row r).Ancestor p c) :
    ∃ t, ((B k).row t).Ancestor (f p) (f c) ∧ (B k).rootAt t (f c) = f ((A k).rootAt r c) := by
  apply (h.chain hc a).exact_row
  rcases ((A k).row r).root_ancestor_or_eq c with g | g
  · exact h.chain hc g
  · have z : (A k).rootAt r c = c := g
    have w : (A k).rootAt r c = (A k).rootAt r p := ParentForest.root_eq_of_ancestor a
    have := (A k).rootAt_le r p
    have := a.lt
    omega

theorem exact_parent (h : Maps A B f n) (hc : c < n)
    (a : ((A k).row r).parent c = some p) :
    ∃ t, ((B k).row t).Ancestor (f p) (f c) ∧ (B k).rootAt t (f c) = f ((A k).rootAt r c) :=
  h.exact_ancestor hc (.direct a)
end Maps

def Agrees (A B : Tower) (n : Nat) : Prop :=
  ∀ k r c, c < n → ((A k).row r).parent c = ((B k).row r).parent c

namespace Agrees
variable {A B D : Tower} {n k r c i q : Nat}
theorem flip (h : Agrees A B n) : Agrees B A n :=
  fun k r c hc => (h k r c hc).symm

theorem root (h : Agrees A B n) (hc : c < n) :
    (A k).rootAt r c = (B k).rootAt r c :=
  ParentForest.root_prefix_congr _ _ n (h k r) c hc

theorem link (h : Agrees A B n) (hc : c < n) (l : Link (A k) q i c) : Link (B k) q i c := by
  obtain ⟨r,a,b⟩ := l
  exact ⟨r,ParentForest.ancestor_prefix_forward _ _ n (h k r) a hc,
    Nat.le_trans b (Nat.le_of_eq (h.root hc))⟩

end Agrees

structure DiagramMap (A B : Tower) (n m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ {i}, i < n → f i < m
  inc : ∀ {i j}, i < j → j < n → f i < f j
  maps : Maps A B f n

def Embeds (s t : Expr) : Prop :=
  ∃ f, DiagramMap (graph s) (graph t) (length s) (length t) f

namespace DiagramMap
variable {A B A' B' : Tower} {f : Nat → Nat} {n m : Nat}

theorem le (h : DiagramMap A B n m f) {i j} (ij : i ≤ j) (hj : j < n) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le ij with rfl | p
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h.inc p hj)

theorem restrict (h : DiagramMap A B n m f)
    {n' m'} (a : Agrees A' A n') (b : Agrees B' B m')
    (le : n' ≤ n) (hb : ∀ {i}, i < n' → f i < m') : DiagramMap A' B' n' m' f := by
  refine ⟨hb, fun e t => h.inc e (Nat.lt_of_lt_of_le t le), ?_⟩
  intro k r c p hc hp
  rw [a.root hc]
  exact Agrees.link (Agrees.flip b) (hb hc)
    (h.maps (Nat.lt_of_lt_of_le hc le) ((a k r c hc).symm.trans hp))
end DiagramMap

theorem agree_take (s : Expr) (n : Nat) : Agrees (graph (s.take n)) (graph s) n :=
  fun k r c hc => (((sequence_take_layers_agree s.values s.legal n k).rows r).2 c hc).symm

theorem length_take (s : Expr) (n : Nat) (h : n ≤ length s) :
    length (s.take n) = n := by
  simp only [length, Expr.take, List.length_take]
  exact Nat.min_eq_left h

abbrev Bad (s : Expr) (z : RootAddress) :=
  findBadRoot s.values s.legal (length s-1) = some z

abbrev Bad.edge {s : Expr} {z : RootAddress} (h : Bad s z) :=
  (findBadRoot_sound s.values s.legal _ h).2

abbrev Bad.coords {s : Expr} {z : RootAddress} (h : Bad s z) :=
  badCoordinates (base s) (Bad.edge h)

abbrev Bad.copies {s : Expr} {z : RootAddress} (h : Bad s z) : Tower :=
  expandedMountain (base s) (Bad.edge h)

namespace Bad
variable {s : Expr} {z : RootAddress}

theorem left (h : Bad s z) : z.column < length s - 1 :=
  (Bad.coords h).root_lt_last

theorem nonempty (h : Bad s z) : 0 < length s := by have := h.left; omega

theorem width (h : Bad s z) (b : Nat) :
    length (expand s b) = (Bad.coords h).width b := by
  change (expandValues s.values s.legal b).length = _
  rw [expandValues_of_badRoot _ _ _ h, reconstructedValues_length]
  rfl

theorem agree (h : Bad s z) (b : Nat) :
    Agrees (graph (expand s b)) (Bad.copies h) (length (expand s b)) :=
  fun k r _ hc => expandValues_parent_of_badRoot _ _ b h k r hc

theorem agree_start (h : Bad s z) :
    Agrees (Bad.copies h) (graph s) (length s - 1) :=
  fun k r _ hc => expandedMountain_parent_original _ (Bad.edge h) k r hc

theorem first (h : Bad s z) : length s - 1 < length (expand s 1) := by
  rw [h.width]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) (Bad.coords h).length_pos)

theorem upper (h : Bad s z) {k r p}
    (hp : ((graph s k).row r).parent (length s - 1) = some p) :
    k ≤ z.layer ∧ (k = z.layer → r ≤ z.row) := by
  constructor
  · apply Nat.le_of_not_lt
    intro le
    have hv := layers_value_antitone (base s) (show z.layer+1 ≤ k from le) (length s-1)
    rw [badAt_next_layer_one (Bad.edge h)] at hv
    have pos := (layers (base s) k).positive (length s-1)
    have hn := (layers (base s) k).row.parent_none_of_one
      (show (layers (base s) k).row.value (length s-1) = 1 by omega)
    have h0 : (graph s k).height (length s-1) ≤ 0 :=
      ((graph s k).parent_none_iff _ _).mp hn
    have hr := (graph s k).parent_source hp
    omega
  · rintro rfl
    have hh : (graph s z.layer).height (length s-1) = z.row+1 :=
      (badAt_height_and_top (Bad.edge h)).1
    have := (graph s z.layer).parent_source hp
    omega

end Bad
end OneY.Normalization
