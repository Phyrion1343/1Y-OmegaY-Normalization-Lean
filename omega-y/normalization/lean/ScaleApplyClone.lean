import ScaleClonePath

/-!
Reattaching the untouched suffix after splitting the last high branch. Both the adjusted last column and the repeated case preserve the entire rank.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
theorem Accept.clone (i : Ins S A (a+1) n) (o : Ordered A)
    (s : Same T A (a+1)) (w : T.n = x+1+1) (v : Touch T (a+1) (x+1))
    (u : ∀ {M}, Uses A (a+1+n) a M → T M a (a+1))
    (h : ∀ {M i}, i < a → (T M i (a+1) ↔ T M i a)) (ot : Ordered T) :
    Accept S T (a+1) := by
  intro j t l b c _
  rw [w] at b
  rcases Nat.eq_or_lt_of_le l with r|r
  case inr => exact allows_touch (ot.interval v r (by omega)) (Nat.le_refl _) _ _
  subst j
  intro M z e v' m
  have eq : a+1+n ≤ push (a+1) n t := by rw [push_right c];omega
  have b' := (i.early_bit e).mpr v'
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with j|j
  · subst z;exact False.elim (m (u ⟨_,eq,b'⟩))
  obtain ⟨b,k',f,g,y,w'⟩ := o (show a < push (a+1) n t by omega) j b'
    (fun d => m ((h j).mpr ((s (Nat.lt_succ_self _)).mpr d)))
  exact ⟨_,_,f,(h g).mpr ((s (Nat.lt_succ_self _)).mpr y),
    fun x' z' => w' ((i.early_bit x').mpr z')⟩

theorem Scene.split_tall {P : Scene n m} (p : Peak P.lhs x K P.a)
    (w : P.lhs.n = x+1) (sup : P.Supports P.rhs 1)
    (weak : ¬ P.rhs K P.a (P.a+1)) (hit : Touch P.rhs P.a (P.a+1))
    (l : P.rhs.n = P.lhs.n+1) (sl : Slide P.lhs P.rhs P.a 1 P.lhs.n) :
    P.B.rho = P.A.rho := by
  apply P.compare_eq
  intro f B Y v
  have ax := p.left
  have m := v.left.mono
  have u := v.left.end_eq ax w
  have b := Rebase.transport_slide sl v.left v.right v.lin v.same (v.refs sup) hit
    (by omega) le_rfl l.ge (P.rightS.trans P.leftS.symm)
  rw [← v.left.width] at b
  refine split_high (v.left.peak ax p) u v.same.symm ?_ ?_ ?_ b
  · intro k i t
    exact (b.late (by rw [u];exact Nat.lt_succ_of_lt (m ax)) le_rfl t).trans
      (v.same (Nat.lt_succ_self _)).symm
  · intro t
    rw [← v.lin.succ (Nat.le_refl _)] at t
    exact weak (v.right.packed.reflect (by omega) t)
  rw [v.right.width,l,v.lin.succ (by omega : P.a ≤ P.lhs.n),v.left.width]

theorem Scene.cloned {P : Scene n m} {p : Peak F x K y} (b : Peak T (x+1) M i)
    (h : Slice p T D Y a 1) (c : Clone F Y a J) (high : TallAt F a J x)
    (j : Joint P.A T D b a K y) (f : F = P.lhs) (t : T = P.rhs)
    (dw : D.n = x+1+1) (z : a = P.a) (o : Proper P) (v : Ordered F) (top : Secured P.S T (a+1) a 1) :
    P.B.rho = P.A.rho := by
  subst F;subst T;subst a
  have sup := o.secure top
  have eq : P.a+1+n = x+1 := P.lenL.symm.trans h.left
  have touch : Touch P.rhs P.a (P.a+1) := ⟨_,(h.end' (Nat.succ_lt_succ h.cut)).mpr c.link⟩
  rcases h.clone_power c high v with ctrl|⟨rfl,m,h'⟩
  case inr => exact split_tall p h.left sup m touch (by rw [h.width,h.left]) h'
  rcases j with ⟨e,l⟩|⟨e,deg,w',l,g',b',ne⟩
  · refine exact_projection (u:=b) h (.inl ctrl) touch rfl rfl sup e ?_
    rintro rfl d' w' m'
    apply o.safe (valid p.bit) (pos p.bit)
    intro risk
    have r' := (P.left.risk (Nat.lt_succ_of_le p.root_le)).mp risk
    rw [eq] at r'
    exact l rfl d' w' m' r'
  subst y
  have risk := (P.left.risk (Nat.lt_succ_of_le p.root_le)).mpr (by rw [eq];exact b' : Risk P.A (P.a+1+n) K)
  have z' := (P.right.risk (Nat.lt_succ_of_le p.root_le)).mp risk
  rw [show P.a+1+m = x+1+1 from P.lenR.symm.trans h.width] at z'
  exact (erased_saturated b h (.inl ctrl)
    ((h.step_or_equal b v dw).resolve_left ne)
    rfl deg w' l g' z' rfl rfl rfl o top).symm

theorem apply_clone {p : Peak F x K y} (b : Peak T (x+1) M i)
    (h : Slice p T D Y a 1) (c : Clone F Y a J)
    (j : Joint A T D b a K y) (dw : D.n = x+1+1) (s : A.take (x+1) = F) (o : Ordered A)
    (e : EndAt A a J x) :
    ∃ S B, Ins S A (a+1) (x-a) ∧ Paste S T B (a+1) ∧ Ordered B ∧ B.rho = A.rho := by
  have l := h.cut
  have w := e.1.path.bound
  have eq : a+1+(x-a) = x+1 := by omega
  have old : Same F A (x+1) := by rw [← s];exact take_same _ _
  have f : Ordered F := by rw [← s];exact o.take _
  have pre := h.pre.trans (old.restrict (by omega))
  have u := e.1.same old (Nat.lt_succ_self _)
  obtain ⟨S,v⟩ := (e.no_later o).omit (by omega)
  obtain ⟨B,b'⟩ := Paste.build (pre.trans v.same) (by rw [h.width];omega) v.size
  have sup : ∀ {M}, Uses A (a+1+(x-a)) a M → T M a (a+1) := by
    intro M z
    rw [eq] at z
    have bit := (h.end' (Nat.succ_lt_succ l)).mpr c.link
    have y' := not_tall e.2 z
    obtain ⟨_,_,n'⟩ := z
    exact lower bit ((pre.loc (Nat.lt_succ_self _)).mpr (loc n')) y'
  have ob := b'.ordered (v.ordered o) h.ordered
    (Accept.clone v o pre h.width (h.clone_path c u f) sup (fun l' => h.clone_earlier l') h.ordered)
  let P : Scene (x-a) (T.n-(a+1)) := ⟨S,A,B,a,v,b'.ins⟩
  have fl : F = P.lhs := by change F = A.take (a+1+(x-a));rw [eq,s]
  exact ⟨S,B,v,b',ob,Scene.cloned (P:=P) b h c u j fl b'.prefix.symm dw rfl
    ⟨o,ob⟩ f (.inl (fun z => sup ((v.uses (Nat.lt_succ_self _)).mp z)))⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.split_tall
#print axioms OmegaY.Normalization.Scale.Table.apply_clone
