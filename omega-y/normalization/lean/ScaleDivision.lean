import ScaleShiftCover

/-!
The split operation separates the checkable local data from the resulting rank and order facts.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {N M' : Addr}
/-- An ordered split, with its last-column bound stated for every
choice of witnesses for the original peak. -/
structure Division (A B : Table) (a : Nat) (J : Addr) (x : Nat) : Prop where
  high : EndAt A a J x
  valid : Ordered B
  rank : B.rho = A.rho
  width : B.n = A.n+1
  same : Same B A (a+1)
  link : B J a (a+1)
  cap : ∀ {M}, B M a (a+1) → M ≤ J
  slide : Slide A B a 1 x
  end_path : Touch B (a+1) (x+1)
  skipped : ∃ S, Ins S A (a+1) (x-a) ∧ Ins S B (a+1) (x+1-a)
  lower : ∀ {K y} (p : Peak (A.take (x+1)) x K y),
    ∃ M i, ∃ b : Peak (B.take (x+1+1)) (x+1) M i, ShiftCover p.down b.down a 1
  data : ∃ Y T D K y M i, ∃ p : Peak (A.take (x+1)) x K y, ∃ b : Peak T (x+1) M i,
    B.take (x+1+1) = T ∧ Clone (A.take (x+1)) Y a J ∧
    Slice p T D Y a 1 ∧ D.n = x+1+1 ∧ Joint A T D b a K y


theorem Ins.original {C : Table} (a' : Ins A B a n) (b : Ins C B a n) : A = C := by
  apply Table.ext (by have := a'.width;have := b.width;omega)
  intro M i j _
  exact a'.rel.symm.trans b.rel

/-- Input-output conditions for a split. These only concern the diagram
and the suffix cut, without rank or reachability of the output. -/
structure SplitAt (A B : Table) (a : Nat) (J : Addr) (x : Nat) : Prop where
  high : EndAt A a J x
  skipped : ∃ S, Ins S A (a+1) (x-a) ∧ Ins S B (a+1) (x+1-a)
  data : ∃ Y T D K y M i, ∃ p : Peak (A.take (x+1)) x K y, ∃ b : Peak T (x+1) M i,
    B.take (x+1+1) = T ∧ Clone (A.take (x+1)) Y a J ∧
    Slice p T D Y a 1 ∧ D.n = x+1+1 ∧ Joint A T D b a K y

theorem Division.shape (d : Division A B a J x) : SplitAt A B a J x :=
  ⟨d.high,d.skipped,d.data⟩

theorem SplitAt.checked (o : Ordered A) (u : SplitAt A B a J x) : Division A B a J x := by
  obtain ⟨e,⟨R,a',i'⟩,Y,T,D,K,y,M,i,p,b,ty,c,h,dw,j⟩ := u
  have l := e.1.path.lt
  have pre : Same (A.take (x+1)) A (x+1) := take_same _ _
  have high := e.1.same pre (Nat.lt_succ_self _)
  obtain ⟨S,B',s,t,ord,eq⟩ := apply_clone b h c j dw rfl o e
  have e' := a'.original s
  subst R
  have st : Same B T (x+1+1) := by rw [← ty];exact (take_same _ _).symm
  have ins := t.ins
  rw [h.width,show x+1+1-(a+1) = x+1-a by omega] at ins
  have bb := i'.unique ins (by
    rw [show a+1+(x+1-a) = x+1+1 by omega]
    have z := t.start
    rw [h.width] at z
    exact st.trans z.symm)
  subst B'
  have p' : Same B Y (x+1) := (st.restrict (Nat.le_succ _)).trans h.end'
  refine ⟨e,ord,eq,by rw [s.width,i'.width];omega,
    ((p'.restrict (Nat.succ_le_succ (Nat.le_of_lt l))).trans c.same).trans (pre.restrict (Nat.le_succ_of_le l)),
    (p' (Nat.succ_lt_succ l)).mpr c.link,
    fun z' => c.cap ((p' (Nat.succ_lt_succ l)).mp z'),?_,
    (h.clone_path c high (o.take _)).change st (Nat.lt_succ_self _),⟨S,s,i'⟩,?_,
    ⟨Y,T,D,_,_,_,_,p,b,ty,c,h,dw,j⟩⟩
  · apply (h.slide.source (pre.symm.restrict (Nat.le_succ _))).target st.symm
    intro i g'
    unfold push;split <;> omega
  intro K' y' p'
  rw [ty]
  obtain ⟨rfl,rfl⟩ := p.unique p'
  exact ⟨M,i,b,h.lower_move b j⟩

theorem Division.build (o : Ordered A) (e : EndAt A a J x)
    (v : Loc A a J) : ∃ B, Division A B a J x := by
  have u := e.1.path
  have w := u.bound
  have l := u.lt
  let F := A.take (x+1)
  have width : F.n = x+1 := Nat.min_eq_left w
  have pre : Same F A (x+1) := take_same _ _
  have high := e.1.same pre (Nat.lt_succ_self _)
  rcases split_last F x with z|⟨K,y,p⟩
  · obtain ⟨_,h⟩ := high.path
    exact False.elim (z h)
  obtain ⟨Y,c⟩ := Clone.build (by rw [width];omega : a < F.n) ((pre.loc (Nat.lt_succ_of_lt l)).mpr v)
  obtain ⟨D,dw,t₀⟩ := c.start_slice p (o.take _) width l
  obtain ⟨T,M,i,b,h,j⟩ := t₀.tight (o.take _) dw A (fun e _ v _ => t₀.clone_hit e v)
  obtain ⟨S,B,s,t,ord,eq⟩ := apply_clone b h c j dw rfl o e
  refine ⟨B,SplitAt.checked o ⟨e,⟨S,s,?_⟩,Y,T,D,_,_,_,_,p,b,?_,c,h,dw,j⟩⟩
  · have r' := t.ins
    rwa [h.width,show x+1+1-(a+1) = x+1-a by omega] at r'
  · have z := t.prefix
    rwa [t.len,h.width] at z

namespace Division
variable (d : Division A B a J x)
include d

theorem left : a < x := d.high.1.path.lt
theorem size : x < A.n := d.high.1.path.bound

theorem earlier (l : i < a) : B M i (a+1) ↔ B M i a :=
  (d.slide.late d.left le_rfl l).trans (d.same (Nat.lt_succ_self _)).symm

theorem move (l : a ≤ j) (u : j < x) :
    ShiftCover (A.take (j+1)) (B.take (j+1+1)) a 1 := by
  have w := d.size
  apply Slide.cover _ l (Nat.min_eq_left (by omega)) (by rw [take_n,d.width];omega)
  apply ((d.slide.restrict u).source (take_same A (j+1))).target (take_same B _).symm
  intro i e
  unfold push;split <;> omega

theorem path (l : a < j) (u : j ≤ x) : Touch B (a+1) (j+1) :=
  d.valid.interval d.end_path (Nat.succ_lt_succ l) (Nat.succ_le_succ u)

end Division

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.SplitAt.checked
#print axioms OmegaY.Normalization.Scale.Table.Division.build
