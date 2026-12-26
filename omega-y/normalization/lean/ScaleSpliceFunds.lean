import ScaleLateChild

/-!
Bounding all children at and before the projection head if the old selection contains the mismatch.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}
variable {w : Gate A} {plan : Plan w}
theorem SelectedAt.widest (v : SelectedAt A i h t) :
    ∃ u, t ≤ u ∧ SelectedAt A i h u ∧ ∀ ⦃b⦄, Strong A i h b → b ≤ u := by
  obtain ⟨u,_,f,y⟩ := finite_pick (SelectedAt A i h) A.n ⟨_,v.path.bound,v⟩
  exact ⟨u,y _ v.path.bound v,f,fun ⦃_⦄ b => y _ b.path.bound b.under⟩

theorem Child.within (a' : Assembly plan S F B c) (v : Child B i j)
    (y : i < w.a) (l : j < F.n) : j ≤ w.a := by
  by_contra b
  apply v.last y
  have z := a'.width
  rcases Nat.lt_or_ge w.x j with g|g
  · have : j = w.x+1 := by omega
    subst j;exact (a'.spacer_child l).path
  exact a'.valid.interval (plan.proj_root.change a'.block (Nat.lt_succ_self _)) (by omega) g

theorem Assembly.child_bounds (a' : Assembly plan S F B c)
    (z : Source A o n M L g) (m : Chart B p₀ n M) (ps : Labels w o p₀)
    (s : Zone B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i) (l : i ≤ w.a)
    (f : w.last ≤ u) (b' : ∀ ⦃b⦄, Strong A i h b → b ≤ u)
    (q : i = w.a → w.x ≤ i+L) :
    degree B i t ≤ degree A i u + L + 2 ∧
    (degree A i u < degree B i t → w.x ≤ i+L) := by
  obtain ⟨b,r'⟩ := a'.suffix_case z m ps s e l
  have w' := w.cut
  have x' := w.current
  have y := a'.width
  by_cases a : w.x ≤ i+L
  · refine ⟨?_,fun _ => a⟩
    have h' : degree B i t ≤ degree A i u + (Finset.Ioc i F.n).card := by
      apply degree.extra (Finset.Ioc i F.n) (fun j => j-F.n+b)
      · intro j x d no
        have l' := d.path.lt
        rw [Finset.mem_Ioc] at no
        rcases r' (by omega : F.n ≤ j) x d with e|⟨_,t,p⟩
        · have := e.1;omega
        exact ⟨b' p,t⟩
      intro j k _ d p _ c' g' t'
      rw [Finset.mem_Ioc] at p g'
      have := d.path.lt;have := c'.path.lt;omega
    rw [Nat.card_Ioc] at h';omega
  have i' : i < w.a := Nat.lt_of_le_of_ne l (mt q a)
  let back' := fun j => if j ≤ w.a then j else j-F.n+b
  have p : ∀ j, j ≤ t → Child B i j → back' j ≤ u ∧ Child A i (back' j) ∧
      (j ≤ w.a ∨ F.n ≤ j ∧ w.a < back' j) := by
    intro j v p
    rcases Nat.lt_or_ge j F.n with x|x
    · have y' := p.within a' i' x
      rw [show back' j = j from if_pos y']
      exact ⟨by omega,p.change a'.pre.symm (by omega),.inl y'⟩
    rcases r' x v p with m|⟨d,h,g⟩
    · have := m.2;omega
    rw [show back' j = j-F.n+b from if_neg (by omega)]
    exact ⟨b' g,h,.inr ⟨x,d⟩⟩
  have u' : degree B i t ≤ degree A i u := by
    apply degree.map back'
    · intro j l t;have y := p j l t;exact ⟨y.1,y.2.1⟩
    intro j k v h u f g
    have y' := (p j v h).2.2
    have z' := (p k u f).2.2
    rcases y' with y'|⟨y',j'⟩ <;> rcases z' with z'|⟨z',k'⟩
    · unfold back' at g;rw [if_pos y',if_pos z'] at g;exact g
    · have e : back' j = j := if_pos y'
      omega
    · have e : back' k = k := if_pos z'
      omega
    · unfold back' at g
      rw [if_neg (by omega : ¬j ≤ w.a),if_neg (by omega : ¬k ≤ w.a)] at g;omega
  omega


theorem Assembly.old_paid (a' : Assembly plan S F B c)
    (z : Source A o n M L g) (m : Chart B p₀ n M) (ps : Labels w o p₀)
    (s : Zone B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i) (l : i ≤ w.a) (x : w.x ≤ t)
    (v : SelectedAt A i h w.last) : Paid B p₀ (n*stride n M) M L i h t := by
  have b := w.cut
  have q := w.current
  have y := Bar.allowed_of_valid s.valid
  have f := Nat.lt_of_le_of_lt l b
  have u := Bar.change_allowed y a'.pre.symm f
  have k : g ≤ h.grade A o n M i :=
    e.trans (z.toChart.pre_grade a'.pre f (v.path.live z.ord)
      (fun _ l' => ps.left _ (l'.trans l)) y)
  have r' : i = w.a → w.x ≤ i+L := by
    intro t'
    subst i
    obtain ⟨h',o',p,_⟩ := v.restore u o n
    have u' := z.small o' (k.trans (grade.mono (Nat.le_refl _) p))
    have y' := u' plan.next (Nat.le_of_lt plan.hit.lt) (.inr plan.hit)
    have := plan.throughA.le;unfold Gate.last at y';unfold Gate.anchor at this;omega
  by_cases d : i = w.a ∧ t = w.x
  · exact Paid.small (by have := r' d.1;have := d.2;have := degree.le B i t;omega)
  have y' : w.a = i → h.test A i w.m := by
    intro o'
    subst i
    exact (a'.head_after s (by omega)).2
  obtain ⟨j,hj,v',p⟩ := v.widest
  have t' := a'.child_bounds z m ps s e l hj p r'
  exact a'.rewrite.correct.paid m z.toChart f (Nat.le_trans (Nat.le_of_lt q) hj) x
    (z.back v' u k) (fun z => z.block w.excess l hj y') v'.path s.path t'.1 t'.2

theorem Assembly.before_head (a' : Assembly plan S F B c)
    (z : Source A o n M L g) (m : Chart B p₀ n M) (ps : Labels w o p₀)
    (s : Zone B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i) (l : i < w.a)
    (x : w.x ≤ t) : Paid B p₀ (n*stride n M) M L i h t := by
  have y := s.under.earlier m.ord l ((Nat.le_of_lt w.cut).trans x)
  exact a'.old_paid z m ps s e (Nat.le_of_lt l) x
    ((y.change a'.pre.symm w.cut).along (.inr plan.throughX))

end Table

end OmegaY.Normalization.Scale
