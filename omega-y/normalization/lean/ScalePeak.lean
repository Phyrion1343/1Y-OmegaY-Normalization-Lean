import ScaleDom

/-!
At the largest address use the last possible ancestor. The seam
copies its whole past and retains precisely the smaller requirements
at that ancestor and further right.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

def Blank (A : Table) (x : ℕ) : Prop := ∀ ⦃h i⦄, ¬ A h i x

structure Peak (A : Table) (x : ℕ) (h : Addr) (a : ℕ) : Prop where
  bit : A h a x
  high : ∀ {g i}, A g i x → g ≤ h ∧ (g = h → i ≤ a)

theorem split_last (A : Table) (x : ℕ) : Blank A x ∨ ∃ h a, Peak A x h a := by
  by_cases l : Blank A x
  · exact .inl l
  right
  unfold Blank at l
  push Not at l
  obtain ⟨g,i,e⟩ := l
  obtain ⟨h,⟨j,v⟩,f⟩ := max_on (A.finite x) ⟨g,i,e⟩
  obtain ⟨a,k,b,y⟩ := last_on (P:=fun i => A h i x) ⟨j,lt v,v⟩
  exact ⟨h,a,b,fun t => ⟨f _ ⟨_,t⟩,fun e => y _ (lt t) (e ▸ t)⟩⟩

namespace Peak

theorem left (p : A.Peak x h a) : a < x := lt p.bit
theorem root_le (p : A.Peak x h a) : h.q ≤ a := le p.bit
theorem bound (p : A.Peak x h a) : x < A.n := Table.bound p.bit
theorem above (p : A.Peak x h a) (s : A g i x) (l : a < i) : g < h :=
  (p.high s).1.lt_of_ne (fun e => l.not_ge ((p.high s).2 e))

theorem unique (p : A.Peak x h a) (e : A.Peak x g z) : h = g ∧ a = z := by
  have t := le_antisymm (e.high p.bit).1 (p.high e.bit).1
  exact ⟨t,le_antisymm ((e.high p.bit).2 t) ((p.high e.bit).2 t.symm)⟩

theorem transport (p : A.Peak x h a)
    (e : ∀ {g i}, A g i x ↔ B g i x) : B.Peak x h a :=
  ⟨e.mp p.bit,fun s => p.high (e.mpr s)⟩

theorem lower_path (p : A.Peak x h a) (s : A g i x) (l : g.q ≤ a) : A g a x :=
  lower p.bit ((localize p.bit l (p.high s).1).mpr (root s)) (p.high s).1

def dec (A : Table) (x : ℕ) (h : Addr) (a : ℕ) : Column := fun g i =>
  if i < a then A g i a else A g i x ∧ g < h

theorem dec_left (l : i < a) : dec A x h a g i ↔ A g i a := by simp [dec,l]
theorem dec_right (l : a ≤ i) : dec A x h a g i ↔ A g i x ∧ g < h := by
  simp [dec,l.not_gt]

theorem dec_far (p : A.Peak x h a) (l : a < i) : dec A x h a g i ↔ A g i x :=
  (dec_right l.le).trans ⟨And.left,fun e => ⟨e,p.above e l⟩⟩

theorem dec_lower (p : A.Peak x h a) (l : g < h) : dec A x h a g i ↔ A g i x := by
  rcases lt_or_ge i a with m|m
  · exact (dec_left m).trans (branch p.bit m l.le).symm
  exact (dec_right m).trans (and_iff_left l)

theorem decrease (p : A.Peak x h a) (l : a < i) :
    Earlier (dec A x h a) (col A x) i := by
  constructor
  · intro r g t e f
    rcases lt_or_ge r a with y|y
    · exact ⟨a,h,y,l,p.bit,fun v => (lt_irrefl _ ((dec_right le_rfl).mp v).2)⟩
    exact (f ((dec_right y).mp e).1).elim
  intro t
  exact lt_irrefl _ ((dec_right le_rfl).mp ((t l).mpr p.bit)).2

theorem dec_order (p : A.Peak x h a) (r : dec A x h a g i) :
    Dom (dec A x h a) (col A i) i := by
  rcases lt_trichotomy i a with l|rfl|l
  · have e : Agree (dec A x h a) (col A a) i :=
      fun ⦃_ _⦄ t => dec_left (t.trans l)
    exact e.dom.trans (order ((dec_left l).mp r))
  · exact Agree.dom (fun ⦃_ _⦄ t => dec_left t)
  exact (p.decrease l).1.trans (order ((p.dec_far l).mp r))

theorem fits (p : A.Peak x h a) : Fits A.bit x (dec A x h a) := by
  refine ⟨?_,?_,?_,?_,fun ⦃_ _⦄ e => p.dec_order e⟩
  · intro g i b
    rcases lt_or_ge i a with y|y
    · exact ⟨loc ((dec_left y).mp b),y.trans p.left⟩
    exact ⟨loc ((dec_right y).mp b).1,lt ((dec_right y).mp b).1⟩
  · intro g i u t e l k
    rcases lt_or_ge i a with y|y
    · exact (dec_left (l.trans y)).trans (branch ((dec_left y).mp e) l k)
    obtain ⟨b,z⟩ := (dec_right y).mp e
    exact (p.dec_lower (k.trans_lt z)).trans (branch b l k)
  · intro g i u e v k
    rcases lt_or_ge i a with y|y
    · exact (dec_left y).mpr (lower ((dec_left y).mp e) v k)
    obtain ⟨b,z⟩ := (dec_right y).mp e
    exact (dec_right y).mpr ⟨lower b v k,k.trans_lt z⟩
  refine ((A.finite a).union (A.finite x)).subset ?_
  rintro g ⟨i,b⟩
  rcases lt_or_ge i a with y|y
  · exact .inl ⟨i,(dec_left y).mp b⟩
  exact .inr ⟨i,((dec_right y).mp b).1⟩

def down (p : A.Peak x h a) : Table := A.put x _ p.fits

@[simp] theorem down_n (p : A.Peak x h a) : p.down.n = x+1 := rfl
theorem down_same (p : A.Peak x h a) : Same p.down A x := put_same _
theorem left_iff (p : A.Peak x h a) (l : i < a) : p.down g i x ↔ A g i a :=
  (put_last p.fits).trans (dec_left l)
theorem right_iff (p : A.Peak x h a) (l : a ≤ i) : p.down g i x ↔ A g i x ∧ g < h :=
  (put_last p.fits).trans (dec_right l)
theorem far_iff (p : A.Peak x h a) (l : a < i) : p.down g i x ↔ A g i x :=
  (put_last p.fits).trans (p.dec_far l)
theorem lower_iff (p : A.Peak x h a) (l : g < h) : p.down g i x ↔ A g i x :=
  (put_last p.fits).trans (p.dec_lower l)
theorem edge_iff (p : A.Peak x h a) : p.down g a x ↔ Loc A a g ∧ g < h :=
  (p.right_iff le_rfl).trans ⟨fun ⟨v,y⟩ => ⟨loc v,y⟩,fun ⟨v,y⟩ => ⟨lower p.bit v y.le,y⟩⟩

end Peak

theorem Ordered.transfer (v : Ordered A) (s : Same B A B.n) : Ordered B := by
  intro i j l
  by_cases e : j < B.n
  · rw [s.colEq e,s.colEq (l.trans e)]
    exact v l
  intro r h _ p
  exact (e (bound p)).elim

theorem Ordered.take (v : Ordered A) (k : ℕ) : Ordered (A.take k) :=
  v.transfer ((take_same A k).restrict (min_le_left _ _))

theorem Ordered.put (o : Ordered A) {U : Column} (v : Fits A x U)
    (g : ∀ i, i < x → Dom U (col A i) i) : Ordered (A.put x U v) := by
  intro i j l
  have s := put_same v
  rcases lt_trichotomy j x with lt|rfl|gt
  · rw [s.colEq lt,s.colEq (l.trans lt)]
    exact o l
  · have e : col (A.put j U v) j = U := column_eq fun _ _ => put_last v
    rw [e,s.colEq l]
    exact g i l
  intro r h _ p
  exact (gt.not_ge (Nat.le_of_lt_succ (bound p))).elim

theorem Ordered.down (o : Ordered A) (p : A.Peak x h a) : Ordered p.down := by
  apply o.put
  intro i l
  rcases lt_trichotomy i a with k|rfl|k
  · have e : Agree (Peak.dec A x h a) (col A a) i :=
      fun ⦃_ _⦄ t => Peak.dec_left (t.trans k)
    exact e.dom.trans (o k)
  · exact Agree.dom (fun ⦃_ _⦄ t => Peak.dec_left t)
  exact (p.decrease k).1.trans (o l)

end Table

end OmegaY.Normalization.Scale
