import Classify
import OrderedSlide

/-! # The first step above the lower image, and saturation at the new anchor -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A D X Y : Table} {x K r y a d k q i j : Nat}

namespace Slice
variable {p : Peak A x K r y}
local notation "H" => Stretch.shift a d

variable {L s z : Nat}

theorem floor_miss (t : Slice p X D Y a d) (e : pull a d q = r) :
    ¬ D K q (push a d y) (x+d) := by
  intro b
  rw [← show push a d x = x+d from t.fx] at b
  have u := t.floor.under b (Nat.lt_succ_self _) (by
    change pull a d (push a d y) < x
    rw [pull_push];exact p.left)
  change p.down K (pull a d q) (pull a d (push a d y)) x at u
  rw [e,pull_push] at u
  exact ((p.right_iff (Nat.le_refl _)).mp u).2 ⟨rfl,rfl,rfl⟩

theorem floor_low {v : Peak A x K r a} (t : Slice v X D Y a d) :
    ¬ D K r a (x+d) := by
  intro b
  have l := t.pos
  rw [← show push a d x = x+d from t.fx] at b
  have h := ((shift_middle t.floor (Nat.lt_succ_self _) t.cut
    (Nat.le_refl _) (by omega)).mp b).2
  rw [pull_left _ v.root_le] at h
  exact ((v.right_iff (Nat.le_refl _)).mp h).2 ⟨rfl,rfl,rfl⟩

theorem at_lower {v : Peak A x K r a} (t : Slice v X D Y a d) (h : Hit X a d x K r a)
    (l : X K r a (a+d)) : X K r (a+d) (x+d) := by
  rcases h with w|⟨rfl,_,w⟩
  · rw [push_base] at w
    rcases Nat.eq_or_lt_of_le v.root_le with e|e
    · subst r
      rw [push_base] at w
      exact refine w l
    · rwa [push_left _ e] at w
  · rwa [push_base] at w

def Ordinary (X : Table) (a d K r y L s z : Nat) :=
  K = L ∧ z = push a d y ∧
    (r = s ∨ (a < s ∧ (a < r ∨ r = a ∧ ¬ X K r a (a+d))))

theorem usual (t : Slice p X D Y a d) (u : Peak X (x+d) L s z) (e : u.down = D)
    (h : y = a → ¬ X K r a (a+d)) : Ordinary X a d K r y L s z := by
  have r' : ∀ q, X K q (push a d y) (x+d) → pull a d q = r →
      K = L ∧ q = s ∧ push a d y = z :=
    fun q b v => lost u b (by rw [e];exact t.floor_miss v)
  rcases t.hit h with w|⟨v,_,w⟩
  · obtain ⟨l,g,j'⟩ := r' _ w (pull_push a d r)
    refine ⟨l,j'.symm,?_⟩
    rcases Nat.lt_trichotomy r a with v|v|v
    · rw [push_left _ v] at g;exact .inl g
    · subst r
      rw [push_base] at g w
      have b := t.pos
      by_cases link : X K a a (a+d)
      · exact .inl (r' a (refine w link) (pull_left _ (Nat.le_refl _))).2.1
      · exact .inr ⟨by omega,.inr ⟨rfl,link⟩⟩
    rw [push_right _ (Nat.le_of_lt v)] at g
    exact .inr ⟨by omega,.inl v⟩
  · subst r
    obtain ⟨l,g,j'⟩ := r' _ w (pull_left _ (Nat.le_refl _))
    exact ⟨l,j'.symm,.inl g⟩

theorem immediate (t : Slice p X D Y a d) (u : Peak X (x+d) L s z) (e : u.down = D) :
    Pattern p u a ∧
      (Ordinary X a d K r y L s z ∨ (K = L ∧ r = s ∧ y = a ∧ z = a ∧
        X K r a (a+d) ∧ ¬ X K r (a+d) (x+d))) := by
  have m : Slide p.down u.down a d (x+1) := by rw [e];exact t.floor
  by_cases h : y = a ∧ X K r a (a+d)
  · obtain ⟨j',v⟩ := h
    subst y
    obtain ⟨z₁,z₂,z₃⟩ := lost u (t.low_hit v) (by rw [e];exact t.floor_low)
    subst L;subst s;subst z
    have r' := t.pos
    exact ⟨⟨t.left,t.width,t.cut,t.pre,m,.inr ⟨rfl,rfl⟩,fun _ _ => (u.down_same t.anchor).mpr v⟩,
      .inr ⟨rfl,rfl,rfl,rfl,v,fun b => by have := (u.high b).2.2 rfl rfl; omega⟩⟩
  have z' := t.usual u e (fun v b => h ⟨v,b⟩)
  refine ⟨⟨t.left,t.width,t.cut,t.pre,m,.inl z'.2.1,?_⟩,.inl z'⟩
  intro v b
  have eq := z'.2.1
  rw [v,b,push_base] at eq
  have := t.pos;omega

theorem saturated {v : Peak A x K r a} (t : Slice v X D Y a d)
    (u : Peak X (x+d) L s z) (h : X K r a (a+d)) (b : X K r (a+d) (x+d))
    (m : ¬ u.down K r (a+d) (x+d)) :
    Saturated v X d ∧ Covered v X a d := by
  obtain ⟨k',q',i'⟩ := lost u b m
  subst L;subst s;subst z
  refine ⟨⟨t.left,t.width,u,h,t.pre,t.slide,?_⟩,t.direct h b⟩
  intro k q i l e ne
  have z' : D k q i (x+d) := by
    rcases Nat.eq_or_lt_of_le l with w|w
    · subst i
      apply Classical.byContradiction
      intro g
      rw [← push_base a d] at g e
      obtain ⟨w,j',_⟩ := t.at_root e g
      have hy := u.high e
      have p' : q ≤ r := hy.2.1 w
      change pull a d q = r at j'
      rw [pull_left _ (Nat.le_trans p' v.root_le)] at j'
      exact ne ⟨rfl,w,j'⟩
    · exact (t.right (by change push a d a < i; rwa [push_base])).mpr e
  rw [← show push a d x = x+d from t.fx] at z'
  have z'' := Stretch.shift_thin t.cut d (lt z')
  obtain ⟨l',u'⟩ := (t.floor (Nat.lt_succ_self _) z'').mp z'
  have j' := (H).strict z''
  have r' := (H).strict (Nat.lt_of_le_of_lt ((H).dn_mono (le z')) z'')
  have s : Same D X ((H).up x) := by rw [t.fx];exact t.start
  exact ⟨(admit_same s j' r').mp l',u'⟩

theorem step_or_equal (t : Slice p X D Y a d) (u : Peak X (x+d) L s z)
    (o : Ordered A) (dw : D.n = x+d+1) :
    u.down = D ∨ Slice p u.down D Y a d := by
  have v := (o.down p).slide t.floor (by omega) t.ordered (t.start.restrict (by have := t.cut;omega))
  rcases u.floor t.start t.above v with g|g
  · exact .inl (g.eq (t.start.trans u.down_same.symm) dw u.down_n).symm
  · exact .inr (t.down_above u g)

end Slice

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Slice.immediate
#print axioms OneY.Normalization.Table.Slice.saturated
