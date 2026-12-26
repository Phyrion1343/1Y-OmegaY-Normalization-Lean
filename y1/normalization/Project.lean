import OrderedCode
import Slice
import OrderedSlide

/-! # Existence of the inverse projection at any first mismatch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A D Y X : Table} {a d x r y K m n : Nat}

/-- Move a column to the right, retaining the original prefix of X. -/
structure Moved (A X Y : Table) (a d x : Nat) : Prop where
  slide : Slide A Y a d (x+1)
  pre : Same Y X (x+d)
  width : Y.n = x+d+1

theorem move_last (t : Slide A X a d x) (h : a < x) : ∃ Y, Moved A X Y a d x := by
  have e : (Stretch.shift a d).up x = x+d := push_right _ (Nat.le_of_lt h)
  exact ⟨t.next,t.next_packed,by rw [← e];exact t.next_same,by rw [t.next_n,e]⟩

theorem Moved.unique (h : Moved A X Y a d x) (g : Moved A X D a d x) (l : a < x) :
    Y = D :=
  (slide_same h.slide g.slide l ((h.pre.trans g.pre.symm).restrict (by omega))).eq h.width g.width

theorem Moved.monotone {B : Table} (h : Moved A X D a d x) (g : Moved B X Y a d x)
    (l : a < x) (s : Short A x B x x) : Short D (x+d) Y (x+d) (x+d) := by
  have e : (Stretch.shift a d).up x = x+d := push_right _ (Nat.le_of_lt l)
  have v := s.map h.slide g.slide (by rw [e]; exact h.pre.trans g.pre.symm)
    (Stretch.shift_thin l d)
  rwa [e] at v

theorem bracket (P : Nat → Prop) (l : m < n) (h : P m) (z : ¬ P n) :
    ∃ b, m ≤ b ∧ P b ∧ ¬ P (b+1) := by
  induction l with
  | refl => exact ⟨_,Nat.le_refl _,h,z⟩
  | @step n l ih =>
    by_cases g : P n
    · exact ⟨n,Nat.le_of_lt l,g,z⟩
    exact ih g

theorem code_cut (o : A.Ordered) (l : x < A.n) (v : 0 < x) :
    ∃ (s : ZeroY.Expr) (w : 0 < length s) (m : Nat), length s = x ∧
      A.take (x+1) = code (snoc s w m) ∧ code s = A.take x := by
  obtain ⟨u,h⟩ := (o.trim (x+1)).represent
  have w : length u = x+1 := by rw [← code_n,h,take_n];omega
  obtain ⟨m,v',b⟩ := snoc_split w v
  exact ⟨u.take x,v',m,by rw [← code_n,code_take,h,take_n,take_n];omega,
    by rw [← b,h],by rw [code_take,h,take_take _ (Nat.le_succ _)]⟩

/-- The projected column lies strictly above the old one, and its
lowered and unlowered images bound the mismatch column. -/
theorem project_exists (h : Slide X X a d x) (l : a < x) (dp : 0 < d)
    (o : X.Ordered) (w : X.n = x+d+1) (g : Filled X a d) (v : Moved X X D a d x)
    (u : Short D (x+d) X (x+d) (x+d)) :
    ∃ F K r y, ∃ p : Peak F x K r y, ∃ L U,
      F.Ordered ∧ Same F X x ∧ Short X x F x x ∧
      Slice p X L U a d ∧ L.n = x+d+1 ∧ U.n = x+d+1 := by
  obtain ⟨s,b,m,z,eq,_⟩ := code_cut (x:=x) o (by omega) (by omega)
  subst x
  let T := fun n => code (snoc s b n)
  have old : Same (T m) X (length s+1) := by
    change Same (code _) _ _; rw [← eq];exact take_same _ _
  have pre (n) : Same X (T n) (length s) :=
    (old.symm.restrict (Nat.le_succ _)).trans (snoc_same b m n)
  have mv : ∀ n, ∃ Y, Moved (T n) X Y a d (length s) :=
    fun n => move_last (h.congr (pre n)) l
  let P := fun n => ∃ Y, Moved (T n) X Y a d (length s) ∧
    Short Y (length s+d) X (length s+d) (length s+d)
  have pm : P m := ⟨D,⟨v.slide.congr old.symm,v.pre,v.width⟩,u⟩
  obtain ⟨k,hk⟩ := X.finite
  have e := show length s = (length s-1)+1 by omega
  obtain ⟨n,r,h'⟩ := snoc_link b e k m
  have pn : ¬ P n := by
    rintro ⟨Y,q,j⟩
    rw [← e] at h'
    have iy := (shift_image q.slide (Nat.lt_succ_self _)).mpr h'
    rw [push_right d (by omega : a ≤ length s-1),push_right _ (Nat.le_of_lt l)] at iy
    exact j.asymm q.pre ⟨length s-1+d,_,_,by omega,iy,fun c => Nat.lt_irrefl _ (hk c),
      fun ⦃_ _ _⦄ r' v' => by omega⟩
  obtain ⟨i,lo,⟨L,t,z⟩,z'⟩ := bracket P r pm pn
  obtain ⟨U,y'⟩ := mv (i+1)
  have bound' : AtMost X U (length s+d) := by
    rcases compare_cols X (length s+d) U (length s+d) (length s+d) with a'|a'|a'
    · exact .inl a'
    · exact .inr a'
    · exact False.elim (z' ⟨U,y',a'⟩)
  obtain ⟨K,r',y,p,hp⟩ := snoc_down b i
  have a' : Short X (length s) (T (i+1)) (length s) (length s) := by
    obtain ⟨j,k,q,rj,hj,nj,zj⟩ := snoc_short b (Nat.lt_succ_of_le lo)
    exact ⟨j,k,q,rj,hj,fun a' => nj ((old (Nat.lt_succ_self _)).mpr a'),
      fun ⦃_ _ _⦄ w' h' => (old (Nat.lt_succ_self _)).symm.trans (zj w' h')⟩
  exact ⟨_,_,_,_,p,L,U,code_ordered _,(pre _).symm,a',
    ⟨by simp,w,l,dp,(pre _).restrict l,by rw [hp];exact t.slide,y'.slide,t.pre,y'.pre.symm,
      z,bound',o,g⟩,t.width,y'.width⟩

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.project_exists
