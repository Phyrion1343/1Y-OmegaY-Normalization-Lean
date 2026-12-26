import Clone
import Erase

/-! # The last-column correction for a split is an inverse projection -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

theorem Filled.one (T : Table) (a : Nat) : Filled T a 1 := by
  intro k q i h z
  have := lt z
  have u := le z
  have e : i = a := by omega
  subst i
  rwa [pull_left 1 u]

/-- An ordinary seam or the higher seam required by the unshifted suffix. -/
def Joint (A X D : Table) (b : Peak X (x+1) k q i) (a K r y : Nat) :=
  (b.down = D ∧ (y = a → X K r a (a+1) → ¬ X K r (a+1) (x+1) →
    ¬Risk A (x+1) r K)) ∨
  (y = a ∧ X K r a (a+1) ∧ X K r (a+1) (x+1) ∧ ¬ b.down K r (a+1) (x+1) ∧
    Risk A (x+1) r K)

theorem Slice.tight {p : Peak F x K r y} (t : Slice p X D Y a 1)
    (o : Ordered F) (dw : D.n = x+1+1) (A : Table)
    (u : y = a → X K r a (a+1) → Risk A (x+1) r K → X K r (a+1) (x+1)) :
    ∃ T k q i, ∃ b : Peak T (x+1) k q i, Slice p T D Y a 1 ∧
      Joint A T D b a K r y := by
  induction X using (InvImage.wf Table.rho Ordinal.lt_wf).induction with
  | h X ih =>
    rcases split_last X (x+1) with w|⟨k,q,i,b⟩
    · obtain ⟨_,_,_,_,l,_⟩ := t.above;exact False.elim (w l)
    refine Classical.byCases (p:=y = a ∧ X K r a (a+1) ∧ Risk A (x+1) r K ∧
      ¬b.down K r (a+1) (x+1)) ?_ ?_
    · rintro ⟨e,l,v,m⟩
      exact ⟨X,k,q,i,b,t,.inr ⟨e,l,u e l v,m,v⟩⟩
    intro f
    rcases t.step_or_equal b o dw with e|e
    · exact ⟨X,k,q,i,b,t,.inl ⟨e,fun g l m v => m (u g l v)⟩⟩
    exact ih b.down (desc_lt (b.desc t.width)) e
      (fun g l v => Classical.byContradiction fun z =>
        f ⟨g,(b.down_same (Nat.succ_lt_succ t.cut)).mp l,v,z⟩)

theorem Clone.start_slice (p : Peak F x K r y) (o : Ordered F) (w : F.n = x+1)
    (l : a < x) (c : Clone F Y a H g) :
    ∃ D, D.n = x+1+1 ∧ Slice p Y D Y a 1 := by
  have m : Slide F Y a 1 (x+1) := by rw [← w]; exact c.moved.packed
  obtain ⟨D,u⟩ := move_last ((m.restrict (Nat.le_succ _)).congr p.down_same.symm) l
  have n := c.width.trans (by rw [w])
  exact ⟨D,u.width,w,n,l,by decide,c.same,u.slide,m,u.pre,Same.refl _ _,
    u.monotone ⟨m,Same.refl _ _,n⟩ l p.short,.inl (fun ⦃_ _ _⦄ _ => Iff.rfl),c.ordered o,.one _ _⟩

theorem Slice.clone_hit {p : Peak F x K r y} (t : Slice p Y D Y a 1)
    (e : y = a) (h : Y K r a (a+1)) : Y K r (a+1) (x+1) := by
  subst y
  have v := (shift_image t.ceil (Nat.lt_succ_self _)).mpr p.bit
  rw [push_base,push_right _ (Nat.le_of_lt t.cut)] at v
  rcases Nat.eq_or_lt_of_le p.root_le with l|l
  · subst r;rw [push_base] at v;exact refine v h
  rwa [push_left _ l] at v

theorem Clone.adjust (p : Peak F x K r y) (o : Ordered F) (w : F.n = x+1)
    (l : a < x) (c : Clone F Y a H g) (A : Table) :
    ∃ T D k q i, ∃ b : Peak T (x+1) k q i, Slice p T D Y a 1 ∧
      Joint A T D b a K r y := by
  obtain ⟨D,d,t⟩ := c.start_slice p o w l
  obtain ⟨T,k,q,i,b,h,e⟩ := t.tight o d A (fun e v _ => t.clone_hit e v)
  exact ⟨T,D,k,q,i,b,h,e⟩

end OneY.Normalization.Table
